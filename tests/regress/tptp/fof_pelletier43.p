fof(def_q, axiom, ! [X, Y] : (q(X, Y) <=> ! [Z] : (f(Z, X) <=> f(Z, Y)))).
fof(goal, conjecture, ! [X, Y] : (q(X, Y) => q(Y, X))).
