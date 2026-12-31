tff(s1_t, type, person : $tType).
tff(s2_t, type, book : $tType).
tff(f_t, type, ( favorite : (person * book) > book )).
tff(p_t, type, likes : (person * book) > $o).
tff(alice_t, type, alice : person).
tff(b1_t, type, b1 : book).
tff(ax1, axiom, ! [P : person, B : book] : likes(P, favorite(P, B))).
tff(ax2, axiom, ! [P : person, B : book] : (likes(P, B) => likes(P, favorite(P, B)))).
tff(goal, conjecture, ? [B : book] : likes(alice, B)).
