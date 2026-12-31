% @args: -t 500
tff(a_t, type, a : $tType).
tff(p_t, type, p : !>[A: $tType]: (A > $o)).
tff(ax, axiom, ![A: $tType, X: A]: (p(A, X) | ~p(A, X))).
