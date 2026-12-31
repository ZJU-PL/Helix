tff(id_t, type, id : !>[A: $tType]: (A > A)).
tff(ax_id, axiom, ![A: $tType, X: A]: id(A, X) = X).
tff(goal, conjecture, ![A: $tType, X: A]: id(A, id(A, X)) = X).
