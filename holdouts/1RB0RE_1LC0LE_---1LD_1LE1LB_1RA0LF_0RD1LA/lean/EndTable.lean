import Endings

/-!
# The table of endings

Written by `py/endings.py`; every row is one evaluation of `play`, checked by the kernel (`table`).  A row `(l, p, a, b)`
says: from the visit with the list `l` the head comes to the visit with the list `p` in `a + b j` passes over what stands
behind.  `phase` puts the rows together: from a rebuild, or from the end of a build phase with separator 4 or 4 4 and
0, 1 or 2 words left, in front of any list `X` or of a barrier `6 10` and `X`, every block of N ≥ 72 ones is covered.
-/

namespace H39050.Endings

open TM Lists Fast Phases

def rows : List (List It × List It × Nat × Nat) := [
  ([.n 0, .n 0, .B 12], [.n 6, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 0, .n 0, .B 13], [.n 0, .n 0, .n 5, .n 6, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 0, .n 0, .B 14], [.n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 12, 1),
  ([.n 0, .n 0, .B 15], [.n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 14, 1),
  ([.n 0, .n 0, .B 16], [.n 6, .n 4, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 0, .n 0, .B 17], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 8, 1),
  ([.n 0, .n 0, .B 18], [.n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 0, .n 0, .B 19], [.n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 10, 1),
  ([.n 0, .n 0, .B 20], [.n 4, .n 8, .n 5, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 0, .n 0, .B 21], [.n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 9, 1),
  ([.n 0, .n 0, .B 22], [.n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 8, 1),
  ([.n 0, .n 0, .B 23], [.n 0, .n 0, .n 20, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 13, .n 6, .n 10], [.n 0, .n 0, .n 5, .n 6, .n 5, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 26, .n 6, .n 10], [.n 6, .n 4, .n 6, .n 6, .Wj, .n 0, .n 0, .N 60, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 27, .n 6, .n 10], [.n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 70, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .n 4, .n 4, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 17, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 35, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 31, .n 6, .n 10], [.n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 50, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 20, .n 6, .n 10], [.n 4, .n 8, .n 5, .n 5, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 21, .n 6, .n 10], [.n 0, .n 0, .n 10, .n 6, .n 6, .Wj, .n 0, .n 0, .N 40, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 22, .n 6, .n 10], [.n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 35, .n 6, .n 6], 4, 0),
  ([.n 0, .n 0, .B 23, .n 6, .n 10], [.n 0, .n 0, .n 20, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 12], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .F, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 13], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 14], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 15], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 10, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 16], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 4, .F, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 17], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 13, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 18], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .F, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 19], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 20], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 21], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 15, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 22], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 23], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 9, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .F, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 13, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 14, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 27, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .Wj, .n 0, .n 0, .N 50, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 41, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 70, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 19, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 20, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 45, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 80, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 22, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .B 23, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .Wj, .n 0, .n 0, .N 40, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 12], [.n 6, .Wk, .n 4, .n 6, .n 11, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 10, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 13], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .F, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 14], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 15], [.n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 16], [.n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 12, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 17], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 18], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 9, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 19], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 20], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 21], [.n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 22], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 11, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 23], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .Wk, .n 4, .n 6, .n 11, .n 6, .Wj, .n 0, .n 0, .N 45, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 13, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 14, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 15, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 55, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 17, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 40, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 19, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 20, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 21, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 22, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .Wj, .n 0, .n 0, .N 50, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 0, .n 0, .B 23, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 12], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 13], [.n 6, .n 6, .Wk, .n 4, .n 6, .n 11, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 14], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 15], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 16], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 17], [.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 8, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 18], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 19], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 8, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 20], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 21], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 22], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 23], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 13, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 4, .n 6, .n 11, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 14, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 15, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 17, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 35, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 4, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 19, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 35, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 20, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 21, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 22, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 6, .n 6, .n 0, .n 0, .B 23, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 4, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 12], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 13], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 14], [.n 6, .Wk, .n 0, .n 0, .n 18, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 15], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 13, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 16], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 17], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 18], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 19], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 20], [.n 6, .Wk, .n 0, .n 0, .n 18, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 21], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 9, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 22], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 23], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 13, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 14, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 18, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 15, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 13, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 4, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 17, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 19, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 20, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 18, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 21, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .Wj, .n 0, .n 0, .N 40, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 22, .n 6, .n 10], [.n 6, .Wk, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 0, .n 0, .B 23, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 12], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 13], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 5, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 14], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 15], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 13, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 16], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 4, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 17], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 18], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 19], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 20], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 21], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 13, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 22], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 23], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 13, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 20, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 14, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 15, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 13, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 4, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 17, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 19, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 20, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 21, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 13, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 22, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 0, .n 0, .B 23, .n 6, .n 10], [.n 6, .n 6, .Wk, .n 0, .n 0, .n 10, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 12], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 13], [.n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 14], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 15], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 16], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 8, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 17], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 9, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 18], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 19], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 20], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 6, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 21], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 22], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 8, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W2], 7, 1),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 23], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 9, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 12, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 13, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 14, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 15, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 16, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 8, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 17, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 9, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 18, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 19, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wk, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 20, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 25, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 21, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 22, .n 6, .n 10], [.n 6, .n 6, .n 6, .Wk, .n 0, .n 0, .n 8, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .Wj, .n 0, .n 0, .N 30, .n 6, .n 6], 4, 0),
  ([.n 6, .n 6, .Wk, .n 4, .n 4, .n 6, .n 6, .n 0, .n 0, .B 23, .n 6, .n 10], [.n 6, .n 6, .n 6, .n 6, .Wk, .n 9, .F, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 6, .n 4, .n 5], 1, 0)]

set_option maxRecDepth 1000000 in
/-- Every row, by the kernel. -/
theorem table : ∀ e ∈ rows, play 900 e.1 = some e.2 := by decide +kernel

/-- What stands in front of the two empty blocks: nothing, or words, a separator and the words left over. -/
inductive Front where
  | rebuild | ends (four2 : Bool) (i : Nat)

def Front.its (h : Nat) : Front → List It
  | .rebuild => []
  | .ends d i => ns h 6 ++ .Wk :: ((if d then [.n 4, .n 4] else [.n 4]) ++ ns i 6)

/-- The same as numbers, with K words. -/
def Front.list (K : Nat) : Front → List Nat
  | .rebuild => []
  | .ends d i => w K ++ ((if d then [4, 4] else [4]) ++ w i)

def bar (b : Bool) : List It := if b then [.n 6, .n 10] else []
def barL (b : Bool) : List Nat := if b then [6, 10] else []

def begins (f : Front) (b : Bool) (h c : Nat) : List It := f.its h ++ .n 0 :: .n 0 :: .B c :: bar b

def fronts : List Front := [.rebuild, .ends false 0, .ends false 1, .ends false 2, .ends true 0, .ends true 1, .ends true 2]

/-- The row for a front, a barrier or none, and a remainder mod 12; the numbers in it are small. -/
def fits (f : Front) (b : Bool) (s : Nat) : Option (List It × List It × Nat × Nat) → Bool
  | none => false
  | some e => (List.range 5).any fun h => (List.range 5).any fun q =>
      e.1 == begins f b h (12 * q + s) && decide (e.2.2.1 ≤ 15) && decide (e.2.2.2 ≤ 1)

theorem all_rows : ∀ i < 7, ∀ b : Bool, ∀ s < 12,
    fits (fronts.getD i .rebuild) b s rows[24 * i + (if b then 12 else 0) + s]? = true := by decide +kernel

theorem row_of {f : Front} (hf : f ∈ fronts) (b : Bool) {s : Nat} (hs : s < 12) : ∃ e ∈ rows, fits f b s (some e) = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
  have h := all_rows i hi b s hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
  cases he : rows[24 * i + (if b then 12 else 0) + s]? with
  | none => rw [he] at h; cases h
  | some e => rw [he] at h; exact ⟨e, List.mem_of_getElem? he, h⟩

theorem den_append (j k : Nat) (t : List Nat) (l m : List It) : den j k 0 t (l ++ m) = den j k 0 (den j k 0 t m) l := by
  induction l with
  | nil => rfl
  | cons a s ih => simp only [List.cons_append, den, ih]

theorem begins_den (j k h c : Nat) (f : Front) (b : Bool) (t : List Nat) :
    den j k 0 t (begins f b h c) = f.list (h + k) ++ 0 :: 0 :: (6 * (2 * j + 3) + c) :: (barL b ++ t) := by
  have e : den j k 0 t (bar b) = barL b ++ t := by cases b <;> rfl
  rw [begins, den_append]
  simp only [den, e, It.den, List.cons_append, List.nil_append]
  cases f with
  | rebuild => rfl
  | ends d i =>
    simp only [Front.its, Front.list]
    rw [den_ns]
    simp only [den, It.den]
    rw [den_append, show ns i 6 = ns i 6 ++ [] by simp, den_ns,
      show w (h + k) = List.replicate h 6 ++ List.replicate k 6 from List.replicate_append_replicate.symm]
    cases d <;> simp only [den, w, List.append_assoc] <;> rfl

/-- **Every ending.** N ≥ 72 ones after two empty blocks, behind one of the seven fronts with K ≥ 4 words, in front of any list
`X` or of a barrier and `X`: the next visit of the left end is given by a row of the table, after at most N/12 + 14 passes. -/
theorem phase {f : Front} (hf : f ∈ fronts) (b : Bool) {N K : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K) {X : Nat → List Nat} {M : Nat}
    (hX : Far X M) (hM : N / 12 + 14 ≤ M) :
    ∃ e ∈ rows, ∃ j k, den j k 0 (X 0) e.1 = f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0) ∧ e.2.2.1 + e.2.2.2 * j ≤ N / 12 + 14 ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0))) (home (den j k 0 (X (e.2.2.1 + e.2.2.2 * j)) e.2.1)) := by
  obtain ⟨e, he, h⟩ := row_of hf b (s := (N - 18) % 12) (by omega)
  obtain ⟨h0, hh, h⟩ := List.any_eq_true.1 h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at h hh hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ed : den ((N - 18) / 12 - q) (K - h0) 0 (X 0) e.1 = f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0) := by
    rw [h1, begins_den, show h0 + (K - h0) = K by omega,
      show 6 * (2 * ((N - 18) / 12 - q) + 3) + (12 * q + (N - 18) % 12) = N by omega]
  have hc : e.2.2.1 + e.2.2.2 * ((N - 18) / 12 - q) ≤ N / 12 + 14 := by
    have : e.2.2.2 * ((N - 18) / 12 - q) ≤ 1 * ((N - 18) / 12 - q) := Nat.mul_le_mul_right _ h3
    omega
  refine ⟨e, he, (N - 18) / 12 - q, K - h0, ed, hc, ?_⟩
  rw [← ed]
  exact ending hX (table e he) (Nat.le_trans hc hM)

/-- The most useful case: behind the ones stands a list of words with any separators, C words at its far end, and any `r`. -/
theorem phase_lev {f : Front} (hf : f ∈ fronts) (b : Bool) {N K C : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K) (hC : N / 12 + 14 ≤ C)
    (s : List (Nat × Nat)) (d : Nat) (r : List Nat) :
    ∃ e ∈ rows, ∃ j k, Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ lev s C (d :: r))))
      (home (den j k 0 (lev s (C - (e.2.2.1 + e.2.2.2 * j)) ((d + 5 * (e.2.2.1 + e.2.2.2 * j)) :: r)) e.2.1)) := by
  have ⟨e, he, j, k, _, _, h⟩ := phase hf b hN hK (far_lev s C (d :: r)) hC
  refine ⟨e, he, j, k, ?_⟩
  simpa only [bump, hd, List.tail_cons, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_comm (5 * _) d] using h

end H39050.Endings
