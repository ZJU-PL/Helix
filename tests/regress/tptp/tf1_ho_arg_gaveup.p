tff(list_t, type, list : $tType > $tType).
tff(map_t, type, map : !>[A: $tType, B: $tType]: (((A > B) * list(A)) > list(B))).
tff(a_t, type, a : $tType).
tff(ax, axiom, ![X: a]: X = X).
