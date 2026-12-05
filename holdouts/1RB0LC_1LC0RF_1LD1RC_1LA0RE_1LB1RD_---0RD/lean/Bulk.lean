import Sweep

/-!
# The round trip on the list of 4k+3 blocks is a running XOR

Away from the two ends of the tape, a round trip of 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD rewrites a list of
blocks `1^(4k+3) 0`.  Read as 4-cell letters, a block is `c^k s` with `c = 1111`, `s = 1110`.

* Rightward sweep (`right_sweep`): the head alternates between C and D from block to block.  A block read in C
  becomes `1^(4a+2) 0 1` (`block_C`), a block read in D becomes `(0101)^b 0 1 1 1` (`block_D`), so the sweep marks
  the parity of the blocks read so far.
* Leftward sweep (`left_sweep`): one rule per pair of blocks (`pair_D`, in `Sweep.lean`), from right to left; the
  pair `(a, b)` comes back as `(1111)^(a+1) (0111)^(b+1)` (`DO_eq`): letters `c = 1111` and `t = 0111` on a grid
  shifted by one cell, `t` marking the start of a block.

As letter words (`s`, `t` = `true`), the pair list `[(a₁,b₁), (a₂,b₂), …]` is read as `0^a₁ 1 0^b₁ 1 0^a₂ 1 …`
before the round trip and comes back as `0^(a₁+1) 1^(b₁+1) 0^(a₂+1) 1^(b₂+1) …`, which is the running XOR of the word
before, moved one letter on (`outWord_running_xor`): run backwards, the round trip is the XOR cellular automaton
(elementary rule 102), as for 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---.  The leftward sweep has a second mode,
set at the right end, which pairs a block read in D with the next one (`pair_D2`, `left_sweep2`, `round_trip2`):
the same letters come out, two cells over (`outWord2_running_xor`).  The two ends of the tape (where the head
turns) are not covered here.

Everything in this file is proved from the machine table by the kernel (no `native_decide`).
-/

namespace H174142

open TM

/-- The letter `c = 1111`. -/
def cL : List Bool := [true, true, true, true]

/-! ## Rightward sweep -/

/-- A block `1^(4k+3) 0` in front of the right tape `R`. -/
def B (k : Nat) (R : Tape) : Tape := app [true, true, true] (rep k cL (cons false R))

/-- Blocks in pairs (the first read in C, the second in D), left to right. -/
def bks : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | (a, b) :: ps, R => B a (B b (bks ps R))

/-- What the rightward sweep leaves of a block read in C, on the left tape `X`. -/
def Cout (a : Nat) (X : Tape) : Tape := app [true, false, true, true] (rep a cL X)
/-- What it leaves of a block read in D. -/
def Dout (b : Nat) (X : Tape) : Tape := app [true, true, true, false] (rep b [true, false, true, false] X)

/-- The left tape the rightward sweep leaves behind `X`. -/
def outR : List (Nat × Nat) → Tape → Tape
  | [], X => X
  | (a, b) :: ps, X => outR ps (Dout b (Cout a X))

/-- Steps of the rightward sweep. -/
def rcost : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: ps => (4 * a + 6) + (4 * b + 8) + rcost ps

/-- The rightward sweep over any list of pairs of blocks. -/
theorem right_sweep (ps : List (Nat × Nat)) :
    ∀ X R : Tape, steps (rcost ps) ⟨X, bks ps R, .C⟩ = some ⟨outR ps X, R, .C⟩ := by
  induction ps with
  | nil => intro X R; rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    intro X R
    have h1 : steps (4 * a + 6) ⟨X, bks ((a, b) :: ps) R, .C⟩ = some ⟨Cout a X, B b (bks ps R), .D⟩ :=
      block_C a X (B b (bks ps R))
    have h2 : steps (4 * b + 8) ⟨Cout a X, B b (bks ps R), .D⟩ = some ⟨Dout b (Cout a X), bks ps R, .C⟩ :=
      block_D b (Cout a X) (bks ps R)
    exact steps_seq trans (steps_seq trans h1 h2) (ih _ R)

/-! ## Leftward sweep -/

/-- The left tape of the leftward sweep, nearest pair first: after the head, each pair `(a, b)` is
`(0101)^b`-reversed, then `1 1 0 1`, `(1111)^a` and the `0 1 1 1` that starts the pair before. -/
def LT : List (Nat × Nat) → Tape → Tape
  | [], Z => Z
  | (a, b) :: qs, Z =>
    rep b [true, false, true, false] (app [true, false, true, true] (rep a cL (app [true, true, true, false] (LT qs Z))))

/-- What the leftward sweep writes for one pair, on the right tape. -/
def DO (a b : Nat) (R : Tape) : Tape :=
  cons true (cons true (rep a cL (app [true, true, false, true] (rep b [true, true, false, true]
    (cons true (cons true R))))))

/-- The right tape the leftward sweep leaves, nearest pair first (so its output ends up innermost). -/
def RT : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | (a, b) :: qs, R => RT qs (DO a b R)

/-- Steps of the leftward sweep. -/
def lcost : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: qs => (20 * a + 8 * b + 28) + lcost qs

/-- The leftward sweep over any list of pairs, nearest pair first. -/
theorem left_sweep (qs : List (Nat × Nat)) :
    ∀ Z R : Tape, steps (lcost qs) ⟨app [true, true, false] (LT qs Z), app [true, true, false] R, .D⟩ =
      some ⟨app [true, true, false] Z, app [true, true, false] (RT qs R), .D⟩ := by
  induction qs with
  | nil => intro Z R; rfl
  | cons q qs ih =>
    obtain ⟨a, b⟩ := q
    intro Z R
    have h1 : steps (20 * a + 8 * b + 28)
        ⟨app [true, true, false] (LT ((a, b) :: qs) Z), app [true, true, false] R, .D⟩ =
        some ⟨app [true, true, false] (LT qs Z), app [true, true, false] (DO a b R), .D⟩ :=
      pair_D a b (LT qs Z) R
    exact steps_seq trans h1 (ih Z (DO a b R))

/-! ## The two sweeps fit together -/

theorem LT_append (qs rs : List (Nat × Nat)) (Z : Tape) : LT (qs ++ rs) Z = LT qs (LT rs Z) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => obtain ⟨a, b⟩ := q; simp only [List.cons_append, LT, ih]

/-- The rightward sweep leaves exactly the left tape the leftward sweep reads (pairs in reverse order), when the
tape left of the first block ends in `0 1 1 1`. -/
theorem outR_eq_LT (ps : List (Nat × Nat)) :
    ∀ Z : Tape, outR ps (app [true, true, true, false] Z) = app [true, true, true, false] (LT ps.reverse Z) := by
  induction ps with
  | nil => intro Z; rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    intro Z
    have e : Dout b (Cout a (app [true, true, true, false] Z)) =
        app [true, true, true, false] (LT [(a, b)] Z) := rfl
    rw [outR, e, ih, List.reverse_cons, LT_append]

/-! ## The output as letters -/

/-- Letter words on a right tape, left to right: `true` is `t = 0111`, `false` is `c = 1111`. -/
def lets : List Bool → Tape → Tape
  | [], R => R
  | z :: zs, R => app (if z then [false, true, true, true] else cL) (lets zs R)

theorem lets_append (u v : List Bool) (R : Tape) : lets (u ++ v) R = lets u (lets v R) := by
  induction u with
  | nil => rfl
  | cons z zs ih => simp only [List.cons_append, lets, ih]

theorem lets_replicate (n : Nat) (z : Bool) (R : Tape) :
    lets (List.replicate n z) R = rep n (if z then [false, true, true, true] else cL) R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, lets, ih]; rfl

/-- One pair comes back as `(1111)^(a+1) (0111)^(b+1)`. -/
theorem DO_eq (a b : Nat) (R : Tape) :
    DO a b R = rep (a + 1) cL (rep (b + 1) [false, true, true, true] R) := by
  have r1 : ∀ Y : Tape, app [true, true] (rep a cL Y) = rep a cL (app [true, true] Y) :=
    fun Y => rep_rotate a [true, true] cL cL rfl Y
  have r2 : ∀ Y : Tape, app [false, true] (rep b [true, true, false, true] Y) =
      rep b [false, true, true, true] (app [false, true] Y) :=
    fun Y => rep_rotate b [false, true] [true, true, false, true] [false, true, true, true] rfl Y
  show app [true, true] (rep a cL (app [true, true, false, true] (rep b [true, true, false, true]
    (app [true, true] R)))) = _
  rw [r1, app_app, show [true, true] ++ [true, true, false, true] = cL ++ [false, true] from rfl, ← app_app, r2,
    app_app, show [false, true] ++ [true, true] = [false, true, true, true] from rfl, rep_app_comm, rep_app_comm]

/-- The letter word of a list of pairs before the round trip: block `1^(4k+3) 0` is `c^k s`, `s = true`. -/
def inWord : List (Nat × Nat) → List Bool
  | [] => []
  | (a, b) :: ps => (List.replicate a false ++ [true]) ++ (List.replicate b false ++ [true]) ++ inWord ps

/-- The letter word after it: pair `(a, b)` is `c^(a+1) t^(b+1)`, `t = true`. -/
def outWord : List (Nat × Nat) → List Bool
  | [] => []
  | (a, b) :: ps => List.replicate (a + 1) false ++ List.replicate (b + 1) true ++ outWord ps

theorem RT_append (qs rs : List (Nat × Nat)) (R : Tape) : RT (qs ++ rs) R = RT rs (RT qs R) := by
  induction qs generalizing R with
  | nil => rfl
  | cons q qs ih => obtain ⟨a, b⟩ := q; exact ih (DO a b R)

theorem RT_eq_lets (ps : List (Nat × Nat)) : ∀ R : Tape, RT ps.reverse R = lets (outWord ps) R := by
  induction ps with
  | nil => intro R; rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    intro R
    rw [List.reverse_cons, RT_append, ih, outWord, lets_append, lets_append, lets_replicate, lets_replicate]
    exact DO_eq a b _

/-- **A whole round trip, given the turn at the right end.**  If the head, coming to the right end in C after the
blocks, turns there and comes back in D on the last cell of the last pair (taking `n` steps and leaving `R'` to the
right), then the blocks `bks ps R` come back as the letter word `outWord ps` (in letters `1111` and `0111`). -/
theorem round_trip (ps : List (Nat × Nat)) (Z R R' : Tape) (n : Nat)
    (hturn : steps n ⟨app [true, true, true, false] (LT ps.reverse Z), R, .C⟩ =
      some ⟨app [true, true, false] (LT ps.reverse Z), app [true, true, false] R', .D⟩) :
    steps (rcost ps + n + lcost ps.reverse) ⟨app [true, true, true, false] Z, bks ps R, .C⟩ =
      some ⟨app [true, true, false] Z, app [true, true, false] (lets (outWord ps) R'), .D⟩ := by
  have h1 := right_sweep ps (app [true, true, true, false] Z) R
  rw [outR_eq_LT] at h1
  have h3 := left_sweep ps.reverse Z R'
  rw [RT_eq_lets] at h3
  exact steps_seq trans (steps_seq trans h1 hturn) h3

/-! ## The letter words: a running XOR -/

/-- Prefix XOR: the `i`-th output is the XOR of `c` and the first `i + 1` inputs. -/
def pxor : Bool → List Bool → List Bool
  | _, [] => []
  | c, x :: xs => (c ^^ x) :: pxor (c ^^ x) xs

theorem pxor_append (c : Bool) (u v : List Bool) :
    pxor c (u ++ v) = pxor c u ++ pxor ((u.foldl (· ^^ ·) c)) v := by
  induction u generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, pxor, ih, List.foldl]

theorem pxor_replicate_false (c : Bool) (n : Nat) : pxor c (List.replicate n false) = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, pxor, Bool.xor_false, ih, List.replicate_succ]

theorem foldl_replicate_false (c : Bool) (n : Nat) : (List.replicate n false).foldl (· ^^ ·) c = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl, Bool.xor_false, ih]

/-- **The round trip is a running XOR.**  The word after it, followed by one more `c`, is `c` followed by the
running XOR of the word before it. -/
theorem outWord_running_xor (ps : List (Nat × Nat)) :
    outWord ps ++ [false] = false :: pxor false (inWord ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    rw [outWord, inWord, pxor_append, pxor_append, pxor_append]
    have f1 : (List.replicate a false ++ [true]).foldl (· ^^ ·) false = true := by
      rw [List.foldl_append, foldl_replicate_false]; rfl
    have f2 : (List.replicate b false ++ [true]).foldl (· ^^ ·) true = false := by
      rw [List.foldl_append, foldl_replicate_false]; rfl
    have f3 : (List.replicate a false ++ [true] ++ (List.replicate b false ++ [true])).foldl (· ^^ ·) false = false := by
      rw [List.foldl_append, f1, f2]
    have p1 : pxor true (List.replicate b false ++ [true]) = List.replicate b true ++ [false] := by
      rw [pxor_append, pxor_replicate_false, foldl_replicate_false]; rfl
    rw [f1, f3, p1, List.append_assoc, List.append_assoc, ih]
    simp only [List.replicate_succ, List.cons_append, List.append_assoc, pxor_replicate_false, pxor,
      foldl_replicate_false, List.nil_append, Bool.false_xor]

/-! ## The other mode of the leftward sweep

Which blocks the leftward sweep takes together is decided at the right end.  Above (`pair_D`) it takes a block read
in C with the next one, read in D.  In the other mode it takes a block read in D with the next one, read in C
(`pair_D2`).  The letters that come out are the same, on a grid two cells over (`RT2_eq_lets`,
`outWord2_running_xor`). -/

/-- Blocks in pairs (the first read in D, the second in C), left to right. -/
def bks2 : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | (b, a) :: ps, R => B b (B a (bks2 ps R))

/-- The left tape the rightward sweep leaves behind `X`, pairs read D then C. -/
def outR2 : List (Nat × Nat) → Tape → Tape
  | [], X => X
  | (b, a) :: ps, X => outR2 ps (Cout a (Dout b X))

/-- Steps of the rightward sweep over pairs read D then C. -/
def rcost2 : List (Nat × Nat) → Nat
  | [] => 0
  | (b, a) :: ps => (4 * b + 8) + (4 * a + 6) + rcost2 ps

/-- The rightward sweep, started in D. -/
theorem right_sweep2 (ps : List (Nat × Nat)) :
    ∀ X R : Tape, steps (rcost2 ps) ⟨X, bks2 ps R, .D⟩ = some ⟨outR2 ps X, R, .D⟩ := by
  induction ps with
  | nil => intro X R; rfl
  | cons p ps ih =>
    obtain ⟨b, a⟩ := p
    intro X R
    have h1 : steps (4 * b + 8) ⟨X, bks2 ((b, a) :: ps) R, .D⟩ = some ⟨Dout b X, B a (bks2 ps R), .C⟩ :=
      block_D b X (B a (bks2 ps R))
    have h2 : steps (4 * a + 6) ⟨Dout b X, B a (bks2 ps R), .C⟩ = some ⟨Cout a (Dout b X), bks2 ps R, .D⟩ :=
      block_C a (Dout b X) (bks2 ps R)
    exact steps_seq trans (steps_seq trans h1 h2) (ih _ R)

/-- The left tape of the leftward sweep in the other mode, nearest pair first. -/
def LT2 : List (Nat × Nat) → Tape → Tape
  | [], Z => Z
  | (b, a) :: qs, Z =>
    app [true, true] (rep a cL (app [true, true, true, false] (rep b [true, false, true, false]
      (app [true, false] (LT2 qs Z)))))

/-- What the leftward sweep in the other mode writes for one pair, on the right tape. -/
def DO2 (b a : Nat) (R : Tape) : Tape :=
  app [true, true, false, true] (rep b [true, true, false, true] (app [true, true, true] (rep a cL (cons true R))))

/-- The right tape it leaves, nearest pair first. -/
def RT2 : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | (b, a) :: qs, R => RT2 qs (DO2 b a R)

/-- Steps of the leftward sweep in the other mode. -/
def lcost2 : List (Nat × Nat) → Nat
  | [] => 0
  | (b, a) :: qs => (32 * a + 8 * b + 40) + lcost2 qs

/-- The leftward sweep in the other mode, over any list of pairs, nearest pair first. -/
theorem left_sweep2 (qs : List (Nat × Nat)) :
    ∀ Z R : Tape, steps (lcost2 qs) ⟨cons false (LT2 qs Z), app [true, true, false] R, .D⟩ =
      some ⟨cons false Z, app [true, true, false] (RT2 qs R), .D⟩ := by
  induction qs with
  | nil => intro Z R; rfl
  | cons q qs ih =>
    obtain ⟨b, a⟩ := q
    intro Z R
    have h1 : steps (32 * a + 8 * b + 40) ⟨cons false (LT2 ((b, a) :: qs) Z), app [true, true, false] R, .D⟩ =
        some ⟨cons false (LT2 qs Z), app [true, true, false] (DO2 b a R), .D⟩ :=
      pair_D2 a b (LT2 qs Z) R
    exact steps_seq trans h1 (ih Z (DO2 b a R))

theorem LT2_append (qs rs : List (Nat × Nat)) (Z : Tape) : LT2 (qs ++ rs) Z = LT2 qs (LT2 rs Z) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => obtain ⟨b, a⟩ := q; simp only [List.cons_append, LT2, ih]

/-- The rightward sweep leaves exactly what the leftward sweep in the other mode reads. -/
theorem outR2_eq_LT2 (ps : List (Nat × Nat)) :
    ∀ Z : Tape, outR2 ps (app [true, false] Z) = app [true, false] (LT2 ps.reverse Z) := by
  induction ps with
  | nil => intro Z; rfl
  | cons p ps ih =>
    obtain ⟨b, a⟩ := p
    intro Z
    have e : Cout a (Dout b (app [true, false] Z)) = app [true, false] (LT2 [(b, a)] Z) := rfl
    rw [outR2, e, ih, List.reverse_cons, LT2_append]

/-- One pair comes back as `(0111)^(b+1) (1111)^(a+1)`, two cells over. -/
theorem DO2_eq (b a : Nat) (R : Tape) :
    DO2 b a (app [true, true] R) =
      app [true, true] (rep (b + 1) [false, true, true, true] (rep (a + 1) cL R)) := by
  have r1 : ∀ Y : Tape, app [false, true] (rep b [true, true, false, true] Y) =
      rep b [false, true, true, true] (app [false, true] Y) :=
    fun Y => rep_rotate b [false, true] [true, true, false, true] [false, true, true, true] rfl Y
  have r2 : ∀ Y : Tape, app [true] (rep a cL Y) = rep a cL (app [true] Y) :=
    fun Y => rep_rotate a [true] cL cL rfl Y
  show app [true, true] (app [false, true] (rep b [true, true, false, true] (app [true, true] (app [true]
    (rep a cL (app [true] (app [true, true] R))))))) = _
  rw [r1, r2]
  show app [true, true] (rep b [false, true, true, true] (app [false, true, true, true] (rep a cL (app cL R)))) = _
  rw [rep_app_comm, rep_app_comm]

/-- The letter word of pairs read D then C before the round trip. -/
def inWord2 : List (Nat × Nat) → List Bool
  | [] => []
  | (b, a) :: ps => (List.replicate b false ++ [true]) ++ (List.replicate a false ++ [true]) ++ inWord2 ps

/-- The letter word after it: pair `(b, a)` is `t^(b+1) c^(a+1)`. -/
def outWord2 : List (Nat × Nat) → List Bool
  | [] => []
  | (b, a) :: ps => List.replicate (b + 1) true ++ List.replicate (a + 1) false ++ outWord2 ps

theorem RT2_append (qs rs : List (Nat × Nat)) (R : Tape) : RT2 (qs ++ rs) R = RT2 rs (RT2 qs R) := by
  induction qs generalizing R with
  | nil => rfl
  | cons q qs ih => obtain ⟨b, a⟩ := q; exact ih (DO2 b a R)

theorem RT2_eq_lets (ps : List (Nat × Nat)) :
    ∀ R : Tape, RT2 ps.reverse (app [true, true] R) = app [true, true] (lets (outWord2 ps) R) := by
  induction ps with
  | nil => intro R; rfl
  | cons p ps ih =>
    obtain ⟨b, a⟩ := p
    intro R
    rw [List.reverse_cons, RT2_append, ih, outWord2, lets_append, lets_append, lets_replicate, lets_replicate]
    exact DO2_eq b a _

/-- **The round trip in the other mode.**  Started in D after the first block (read in C) left the tape `1 0` +
`Z`, with the turn at the right end as a hypothesis, the blocks come back as the letter word `outWord2 ps`, two
cells over from the first mode. -/
theorem round_trip2 (ps : List (Nat × Nat)) (Z R R' : Tape) (n : Nat)
    (hturn : steps n ⟨app [true, false] (LT2 ps.reverse Z), R, .D⟩ =
      some ⟨cons false (LT2 ps.reverse Z), app [true, true, false] (app [true, true] R'), .D⟩) :
    steps (rcost2 ps + n + lcost2 ps.reverse) ⟨app [true, false] Z, bks2 ps R, .D⟩ =
      some ⟨cons false Z, app [true, true, false] (app [true, true] (lets (outWord2 ps) R')), .D⟩ := by
  have h1 := right_sweep2 ps (app [true, false] Z) R
  rw [outR2_eq_LT2] at h1
  have h3 := left_sweep2 ps.reverse Z (app [true, true] R')
  rw [RT2_eq_lets] at h3
  exact steps_seq trans (steps_seq trans h1 hturn) h3

/-- **The other mode is also a running XOR.**  It starts after an odd number of blocks, so the running XOR starts
from `true`. -/
theorem outWord2_running_xor (ps : List (Nat × Nat)) :
    outWord2 ps ++ [true] = true :: pxor true (inWord2 ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨b, a⟩ := p
    rw [outWord2, inWord2, pxor_append, pxor_append]
    have f1 : (List.replicate b false ++ [true]).foldl (· ^^ ·) true = false := by
      rw [List.foldl_append, foldl_replicate_false]; rfl
    have f2 : (List.replicate a false ++ [true]).foldl (· ^^ ·) false = true := by
      rw [List.foldl_append, foldl_replicate_false]; rfl
    have f3 : (List.replicate b false ++ [true] ++ (List.replicate a false ++ [true])).foldl (· ^^ ·) true = true := by
      rw [List.foldl_append, f1, f2]
    have p1 : pxor false (List.replicate a false ++ [true]) = List.replicate a false ++ [true] := by
      rw [pxor_append, pxor_replicate_false, foldl_replicate_false]; rfl
    have p0 : pxor true (List.replicate b false ++ [true]) = List.replicate b true ++ [false] := by
      rw [pxor_append, pxor_replicate_false, foldl_replicate_false]; rfl
    rw [f1, f3, p0, p1, List.append_assoc, List.append_assoc, ih]
    simp only [List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append]

end H174142
