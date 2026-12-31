tff(p_type, type, p : !>[A: $tType, B: $tType]: $o).
tff(ax, axiom, ![A: $tType]: p(A, A)).
tff(conj, conjecture, ?[A: $tType]: ![B: $tType]: p(A, B)).
