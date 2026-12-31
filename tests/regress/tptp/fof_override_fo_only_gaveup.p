% @args: --fo-sup=only -t 300
fof(a1, axiom, ! [X] : ? [Y] : r(X, Y)).
fof(a2, axiom, ! [X, Y, Z] : ((r(X, Y) & r(Y, Z)) => r(X, Z))).
fof(a3, axiom, ! [X] : ~r(X, X)).
