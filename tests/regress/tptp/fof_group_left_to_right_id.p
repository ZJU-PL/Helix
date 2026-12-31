fof(left_id, axiom, ! [X] : mul(e, X) = X).
fof(left_inv, axiom, ! [X] : mul(inv(X), X) = e).
fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
fof(right_id_goal, conjecture, ! [X] : mul(X, e) = X).
