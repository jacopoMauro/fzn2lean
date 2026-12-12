% Satisfaction: a small all_different model.
% The default mznlib decomposes this constraint; mznlib-optional keeps it native.
include "globals.mzn";
array[1..4] of var 1..4: x;
constraint all_different(x);
solve satisfy;
output ["x = \(x)\n"];
