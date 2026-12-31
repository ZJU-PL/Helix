% Line comment with /* inside it (must NOT start block comment!)
/* Block comment with % inside it
   and spanning multiple lines! */
fof('ax 1', axiom, 'not'('and', "alice")).
fof(ax_2, axiom, ! [X] : (not(and, X) => or(X))).
fof(ax_3, axiom, $distinct(true, false, ite)).
fof(ax_4, axiom, q('X')).
fof(goal, conjecture,
    or("alice")
  & "alice" != "bob"
  & true != ite
  & q('X')).
% Trailing comment with no final newline