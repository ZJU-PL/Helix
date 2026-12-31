tff(a_t, type, a : $tType).
tff(p_t, type, p : !>[A: $tType]: (A > $o)).
tff(ax, axiom, ![X: a]: p(a, X)).
tff(goal, conjecture, ![A: $tType, X: A]: p(A, X)).
