tff(list_t, type, list : $tType > $tType).
tff(nil_t, type, nil : !>[A: $tType]: list(A)).
tff(cons_t, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
tff(hd_t, type, hd : !>[A: $tType]: (list(A) > A)).
tff(hd_ax, axiom, ![A: $tType, X: A, Xs: list(A)]: hd(A, cons(A, X, Xs)) = X).
tff(goal, conjecture, $sum(hd($int, cons($int, 3, nil($int))), 4) = 7).
