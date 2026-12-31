tff(r_t, type, r : $real).
tff(q_t, type, q : $rat).
tff(a1, axiom, r = $sum(1.5, -0.25)).
tff(a2, axiom, q = $sum(3/4, 1/2)).
tff(goal, conjecture,
    r = 1.25e0
  & $to_real(q) = r
  & $to_int(r) = 1
  & $is_int($to_real(5))
  & ~$is_int(r)
  & $is_rat(q)
  & $is_rat(3/4)).
