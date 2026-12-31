% @args: -t 1500
tff(p_int_t, type, p_int : $int > $o).
tff(p_rat_t, type, p_rat : $rat > $o).
tff(p_real_t, type, p_real : $real > $o).
tff(vars_int, axiom, ! [X : $int] : ? [Y : $int] : (p_int(X) => p_int(Y))).
tff(vars_rat, axiom, ! [X : $rat] : ? [Y : $rat] : (p_rat(X) => p_rat(Y))).
tff(vars_real, axiom, ! [X : $real] : ? [Y : $real] : (p_real(X) => p_real(Y))).
tff(q_e_rat, axiom, p_rat($quotient_e(3/9, 3/9))).
tff(q_f_real, axiom, p_real($quotient_f(3.3, 3.3))).
tff(r_t_int, axiom, p_int($remainder_t(-7, 3))).
tff(fl_real, axiom, p_real($floor(3.3))).
tff(cl_rat, axiom, p_rat($ceiling(3/9))).
tff(tr_real, axiom, p_real($truncate(-3.3))).
tff(is_rat_r, axiom, ? [X : $real] : $is_rat(X)).
tff(mixed, conjecture,
    ? [X : $int, Y : $rat, Z : $real] :
      ( Y = $to_rat($sum(X, 2))
      & ($less($to_int(Y), 3) | $greater($to_real(Y), 3.3)) )).
