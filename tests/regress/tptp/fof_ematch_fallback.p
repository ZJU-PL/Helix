% @args: -t 1000
fof(a1, axiom, p(a)).
fof(a2, axiom, ! [X] : (p(X) => p(f(X)))).
fof(a3, axiom, ! [X] : (p(f(f(X))) => q(X))).
fof(g, conjecture, q(a)).
