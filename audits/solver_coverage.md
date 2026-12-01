# Challenge-corpus solver coverage audit

C9 prepares this procedure; its full run is pending V3 on the verification
computer. It is an evidence audit, not a proof of solver correctness. Build the
solver on that computer first and retain its revision and binary hash alongside
the results. With the checkout at its root and both extracted challenge years
and `challengeResults2025.csv` and `challengeResults2026.csv` in
`minizinc-challenge/`, run:

```sh
python3 -B audits/corpus_audit.py --challenge-dir "$PWD/minizinc-challenge" --binary "$PWD/.lake/build/bin/leanfzn" --out "$PWD/tmp/corpus-audit" --cap 30
```

The output directory must not already exist. The runner visits all `.fzn`
files under both year directories sequentially, with a 30-second limit per
solve and per witness re-check. `--cap` can be set for the verification run;
record the actual command. `--instance PATH` may be repeated for a small
spot-check; omit it for V3. It does not collect timing or memory figures.

`summary.json` counts each comparison status and failed instances.
`instances.jsonl` has one record per instance: exit code (`null` means timeout),
classified outcome, first reported unsupported reason for exit 3, each complete
witness re-check and its exit code, the challenge key, CSV statuses, objective,
comparison status, and any contradictions. Numbered stdout, stderr and solution
files preserve the evidence. `unsupported_reasons.json` ranks the exact first
reason strings by instance count; `<reason unavailable>` must be investigated.
The script exits nonzero for a rejected or timed-out witness check, an invalid
solver outcome, or a contradiction reported by the existing challenge oracle.
It requires both CSVs and both year directories. It reuses
`strategy_matrix.py` outcome and objective parsing and `oracle_check.py`'s CSV
matching and contradiction rules. Every reported witness is rechecked using
`leanfzn check`; absence of a witness is represented by an empty list, not a
successful check.

Review every `unmatched`, `objective unavailable`, and `objective kind
unavailable` record manually: these are not successful comparisons. A `no
claim` record has nothing to compare. `compared` means the matching CSV rows
were considered, not that they contain a decisive result. The oracle reports
contradictions where official results supply evidence; missing or inconclusive
results are not agreement. Objective extraction follows the matrix runner and
requires a scalar objective variable printed in the solution. A timeout is an
observation, not a solver exit code or verdict. This audit does not replace V1
or V2.
