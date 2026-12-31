tff(my_s, type, my_s : $tType).
tff(cls_t, type, cls : !>[A: $tType]: $o).
tff(ok_t, type, ok : !>[A: $tType]: $o).
tff(a1, axiom, cls(my_s)).
tff(a2, axiom, ![A: $tType]: (cls(A) => ok(A))).
tff(goal, conjecture, ?[A: $tType]: ok(A)).
