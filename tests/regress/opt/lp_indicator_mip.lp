\ @args: -model
\ comment line
Maximize
 obj: 3 x + 2 y - z + 1.5
Subject To
 c1: x + y <= 10
 c2: b = 1 -> x <= 4
 c3: b = 0 -> y <= 3
 c4: z >= -2
Bounds
 -inf <= z <= 5
 x <= 8
 y <= 7
 w free
Generals
 x
Binary
 b
End
