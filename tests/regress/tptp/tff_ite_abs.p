tff(abs_type, type, my_abs : $int > $int).
tff(abs_def, axiom, ! [X : $int] : my_abs(X) = $ite($less(X, 0), $uminus(X), X)).
tff(goal, conjecture, my_abs(-7) = 7 & my_abs(5) = 5 & ! [X : $int] : $greatereq(my_abs(X), 0)).
