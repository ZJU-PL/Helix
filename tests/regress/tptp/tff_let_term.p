tff(a_t, type, a : $int).
tff(b_t, type, b : $int).
tff(ax1, axiom, b = $let(t : $int, t := $sum(a, 3), $sum(t, t))).
tff(conj, conjecture, b = $sum($product(2, a), 6)).
