cnf(c1, axiom, p(X) | q(X), file('test.p', c1)).
cnf(c2, axiom, ~p(f(Y)) | r(Y), inference(dummy, [status(thm)], [c1])).
cnf(c3, axiom, ~q(f(a))).
cnf(c4, negated_conjecture, ~r(a)).
