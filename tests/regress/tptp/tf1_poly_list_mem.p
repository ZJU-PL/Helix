tff(t1, type, list : $tType > $tType).
tff(t2, type, pair : ($tType * $tType) > $tType).
tff(t3, type, map3 : ($tType * $tType * $tType) > $tType).
tff(f1, type, nil : !>[A: $tType]: list(A)).
tff(f2, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
tff(p1, type, mem : !>[A: $tType]: ((A * list(A)) > $o)).
tff(ax1, axiom, ![A: $tType, X: A]: ![Xs: list(A)]: mem(A, X, cons(A, X, Xs))).
tff(g1, conjecture, mem($int, 1, cons($int, 1, nil($int)))).
