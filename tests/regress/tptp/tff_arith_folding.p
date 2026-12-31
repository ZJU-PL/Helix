tff(goal, conjecture,
    $floor(3.3) = 3.0 & $floor(-3.3) = -4.0
  & $ceiling(3.3) = 4.0 & $ceiling(-3.3) = -3.0
  & $truncate(3.3) = 3.0 & $truncate(-3.3) = -3.0
  & $round(2.5) = 2.0 & $round(3.5) = 4.0
  & $round(-2.5) = -2.0 & $round(-1.5) = -2.0 & $round(-3.5) = -4.0
  & $round(2.3) = 2.0 & $round(2.7) = 3.0 & $round(-2.3) = -2.0 & $round(-2.7) = -3.0
  & $to_int(3/9) = 0 & $to_int(-3/9) = -1 & $to_int(3.3) = 3
  & $quotient_e(3/9, 3/9) = 1/1 & $remainder_e(3/9, 3/9) = 0/1
  & $quotient_e(-7, 3) = -3 & $remainder_e(-7, 3) = 2
  & $quotient_e(7, -3) = -2 & $remainder_e(7, -3) = 1
  & $quotient_f(-7, -3) = 2 & $remainder_f(-7, -3) = -1
  & $quotient_t(-7, 3) = -2 & $remainder_t(-7, 3) = -1).
