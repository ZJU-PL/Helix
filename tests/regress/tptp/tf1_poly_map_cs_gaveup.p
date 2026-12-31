tff(k_t, type, key : $tType).
tff(v_t, type, val : $tType).
tff(map_t, type, map : ($tType * $tType) > $tType).
tff(lookup_t, type, lookup : !>[A: $tType, B: $tType]: ((map(A, B) * A) > B)).
tff(update_t, type, update : !>[A: $tType, B: $tType]: ((map(A, B) * A * B) > map(A, B))).
tff(m0_t, type, m0 : map(key, val)).
tff(k1_t, type, k1 : key).
tff(k2_t, type, k2 : key).
tff(v1_t, type, v1 : val).
tff(ax, axiom, ![A: $tType, B: $tType, M: map(A, B), K: A, V: B]:
    lookup(A, B, update(A, B, M, K, V), K) = V).
tff(goal, conjecture, lookup(key, val, update(key, val, m0, k1, v1), k2) = v1).
