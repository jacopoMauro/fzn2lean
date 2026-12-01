#!/usr/bin/env python3
"""Policy and self-test helpers for `differential.py`.

The exit-status policy is a pure function of the totals, so it can be tested
without Lean or MiniZinc: `decide(totals, allow_documented)` returns the exit
status and the failure reasons.  `differential.py --self-test` exercises it on
synthetic totals and on a fake `minizinc` script, and requires every failure
path to fail; `Tests/Audits/test_differential_policy.py` imports it directly.

Kept separate from `differential.py` so the policy has no import side effects
and the unit test does not need a built oracle.
"""

from __future__ import annotations


def decide(totals: dict, allow_documented: bool = False,
           require_full_coverage: bool = False,
           require_solver_checks: bool = False) -> tuple[int, list[str]]:
    """The exit status for a run, plus the reasons for a failure.

    The rule: a run passes only when it actually compared instances and every
    one of them agreed, with no oracle error, no Lean-side unsupported answer,
    and no unreviewed finding.  An `upstream_shape` rejection (the pinned
    decomposition does not accept that instance shape) is a reported coverage
    gap, not a failure: the *name* is what upstream cannot be asked about.  A missing tool never reaches this function --
    `differential.py` fails before running -- but an empty comparison set does,
    because a shape table with no comparable name would otherwise "pass".

    When `require_solver_checks` is set (`--solver-verdict`), every solver
    contradiction against the checker (`checker_contradiction`), solver/MiniZinc
    verdict disagreement (`solver_mzn_disagree`), and solver error
    (`solver_error`) fails the run even with `allow_documented`, and at least
    one solver verdict must have been cross-checked (`solver_checked > 0`).
    """
    reasons: list[str] = []
    if totals.get("compared", 0) == 0:
        reasons.append("no instance was compared")
    if totals.get("disagree", 0):
        reasons.append(f"{totals['disagree']} disagreement(s)")
    if totals.get("checker_contradiction", 0):
        reasons.append(
            f"CRITICAL: {totals['checker_contradiction']} solver/checker contradiction(s)")
    if totals.get("solver_mzn_disagree", 0):
        reasons.append(
            f"{totals['solver_mzn_disagree']} solver/MiniZinc verdict disagreement(s)")
    if totals.get("solver_error", 0):
        reasons.append(f"{totals['solver_error']} LeanFzn solver error(s)")
    if (require_solver_checks
            and (totals.get("solver_checked", 0)
                 + totals.get("solver_unsupported", 0)
                 + totals.get("solver_unknown", 0)) == 0
            and not totals.get("checker_contradiction", 0)):
        reasons.append("no solver verdict was cross-checked")
    if totals.get("solver_crash", 0):
        reasons.append(f"{totals['solver_crash']} instance(s) crashed the "
                       f"upstream solver")
    if totals.get("solver_unavailable", 0):
        reasons.append(f"{totals['solver_unavailable']} instance(s) could not be "
                       f"decided: the solver binary did not start")
    if totals.get("oracle_error", 0):
        reasons.append(f"{totals['oracle_error']} oracle error(s)")
    if totals.get("lean_unsupported", 0):
        reasons.append(f"{totals['lean_unsupported']} instance(s) with no Lean answer")
    if require_full_coverage and totals.get("uncovered", 0):
        reasons.append(f"{totals['uncovered']} name(s) could not be compared")
    if totals.get("findings", 0) and not allow_documented:
        reasons.append(f"{totals['findings']} documented finding(s) need review "
                       f"(pass --allow-documented to accept them for this run)")
    return (1 if reasons else 0), reasons
