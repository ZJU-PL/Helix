% @args: --tptp-print-model
tff(a_t, type, alpha : $tType).
tff(b_t, type, beta : $tType).
tff(f_t, type, f : alpha > beta).
tff(p_t, type, p : (alpha * beta) > $o).
tff(x0_t, type, x0 : alpha).
tff(ax, axiom, ! [X : alpha] : ? [Y : beta] : (p(X, Y) & f(X) != Y)).
