tff(a_t, type, a : $int).
tff(ax, axiom, a = 2).
tff(conj, conjecture, $let([a : $int, b : $int], [a := 1, b := a], (a = 1 & b = 2))).
