fof(left_id, axiom, ! [X] : mul(e, X) = X).
fof(right_id, axiom, ! [X] : mul(X, e) = X).
fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
fof(invol, axiom, ! [X] : mul(X, X) = e).
fof(comm_goal, conjecture, mul(a, b) = mul(b, a)).
