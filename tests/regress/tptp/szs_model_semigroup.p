% @args: --tptp-print-model
fof(left_id, axiom, ! [X] : mul(e, X) = X).
fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
fof(false_comm, conjecture, ! [X, Y] : mul(X, Y) = mul(Y, X)).
