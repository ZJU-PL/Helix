tff(a_t, type, a : $tType).
tff(b_t, type, b : $tType).
tff(a0_t, type, a0 : a).
tff(b0_t, type, b0 : b).
tff(pair_t, type, pair : ($tType * $tType) > $tType).
tff(list_t, type, list : $tType > $tType).
tff(mk_pair_t, type, mk_pair : !>[A: $tType, B: $tType]: ((A * B) > pair(A, B))).
tff(fst_t, type, fst : !>[A: $tType, B: $tType]: (pair(A, B) > A)).
tff(snd_t, type, snd : !>[A: $tType, B: $tType]: (pair(A, B) > B)).
tff(id_t, type, id : !>[A: $tType]: (A > A)).
tff(const_t, type, kconst : !>[A: $tType, B: $tType]: ((A * B) > A)).
tff(nil_t, type, nil : !>[A: $tType]: list(A)).
tff(cons_t, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
tff(hd_t, type, hd : !>[A: $tType]: (list(A) > A)).
tff(ax_id, axiom, ![A: $tType, X: A]: id(A, X) = X).
tff(ax_k, axiom, ![A: $tType, B: $tType, X: A, Y: B]: kconst(A, B, X, Y) = X).
tff(ax_fst, axiom, ![A: $tType, B: $tType, X: A, Y: B]: fst(A, B, mk_pair(A, B, X, Y)) = X).
tff(ax_snd, axiom, ![A: $tType, B: $tType, X: A, Y: B]: snd(A, B, mk_pair(A, B, X, Y)) = Y).
tff(ax_hd, axiom, ![A: $tType, X: A, Xs: list(A)]: hd(A, cons(A, X, Xs)) = X).
tff(goal, conjecture,
    fst(a, b, hd(pair(a, b), cons(pair(a, b), mk_pair(a, b, id(a, a0), b0), nil(pair(a, b)))))
    = kconst(a, b, a0, b0)).
