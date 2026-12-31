tff(nat_type, type, nat : $tType).
tff(x_t, type, x : nat).
tff(y_t, type, y : nat).
tff(more_t, type, more : (nat * nat) > $o).
tff(less_t, type, less : (nat * nat) > $o).
tff(m, axiom, more(x, y)).
tff(et, axiom, ![Xa: $o]: (~~(Xa) => (Xa))).
tff(satz10b, axiom, ![Xx: nat, Xy: nat]:
    ~(((Xx = Xy) => ~more(Xx, Xy))
      => ~~((more(Xx, Xy) => ~less(Xx, Xy))
            => ~(less(Xx, Xy) => (Xx != Xy))))).
tff(satz10g, conjecture, ~(~less(x, y) => (x = y))).
