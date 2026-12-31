tff(x_t, type, x : $int).
tff(y_t, type, y : $int).
tff(a1, axiom, $less(x, y)).
tff(a2, axiom, $lesseq(y, $sum(x, 1))).
tff(goal, conjecture,
    $difference(y, x) = 1
  & $product(2, y) = $sum($product(2, x), 2)
  & $greater($uminus(x), $uminus(y))
  & $greatereq(y, $sum(x, +1))).
