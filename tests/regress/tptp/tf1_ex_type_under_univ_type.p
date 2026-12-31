tff(p_type, type, p : !>[A: $tType, B: $tType]: $o).
tff(ax1, axiom, ![A: $tType]: ?[B: $tType]: p(A, B)).
tff(ax2, axiom, ![A: $tType]: ~p(A, A)).
