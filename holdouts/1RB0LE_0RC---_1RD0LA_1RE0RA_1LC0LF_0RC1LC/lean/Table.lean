import Pieces

/-! # The rule table of `py/rules.py`, for walls of any length and values of any size

The wall is written as its blocks of 1s, `block n T` being the block of n ones, with a 0 before it, right of the tape T.
In the words of the table a value v is a block of 4v+1, the marker `<S>` a block of 4S+2, a separator 0 a `block 1`.

One bounce sweeps the wall leftwards, turns round and comes back.  `Ret T c o` says: when the head has read the value c+1
that stands right of the wall T, it comes back out in the form `o`, whatever is still to come on its right.  The table is
then a small calculus:

* the turning points (`ret_merge`, `ret_shift`, `ret_marker`, and `ret_flip`, `ret_flip_block`, `ret_flip_block4`,
  `ret_flip_inner` at the left end or at a block `[4k]`);
* what stands right of them (`ret_value`, `ret_push`, `ret_at_marker`, `ret_bare`, and after a flip `ret_flip_value`,
  `ret_flip_bare`);
* the right end (`bounce`, `end_step_row`, `bounce_turn`, and `flip_bounce` after a flip).

The rows of the table for whole walls are the corollaries at the end. -/

namespace H36703

open TM

/-- `a` reaches `b` in at least one step. -/
def Reach (a b : Config) : Prop := ∃ n, steps (n + 1) a = some b

theorem Reach.of {n : Nat} {a b : Config} (h : steps n a = some b) (hn : 0 < n) : Reach a b :=
  ⟨n - 1, by rw [show n - 1 + 1 = n by omega]; exact h⟩

theorem Reach.trans {a b c : Config} : Reach a b → Reach b c → Reach a c
  | ⟨n, h⟩, ⟨m, k⟩ => ⟨n + 1 + m, by have := steps_seq H36703.trans h k; rwa [show n + 1 + (m + 1) = n + 1 + m + 1 by omega] at this⟩

/-- n ones right of the tape T. -/
def ones (n : Nat) (T : Tape) : Tape := rep n [true] T
/-- A 0 and a block of n ones, right of the tape T. -/
def block (n : Nat) (T : Tape) : Tape := ones n (cons false T)
/-- n blocks of a single 1. -/
def lones (n : Nat) (T : Tape) : Tape := rep n [true, false] T

/-- The head stands on the last cell of the wall T, having read the value c+1 on its right. -/
def inF (T : Tape) (c : Nat) (R : Tape) : Config :=
  ⟨tail T, cons (T 0) (app [false, false, true, false, false, true] (rep c [true, false, false, false] (app [true, false, false, true] R))), .E⟩
/-- On the way out of an ordinary bounce, right of the wall `block 5 (block 1 Y)`. -/
def outD (Y R : Tape) : Config := ⟨block 1 (block 5 (block 1 Y)), R, .D⟩
/-- On the way out after a flip, right of the wall `block 2 Y`. -/
def outB (Y R : Tape) : Config := ⟨cons false (block 2 Y), R, .C⟩
/-- On the way out just behind a marker `<0>`, right of the wall `block 6 Y`. -/
def outM (Y R : Tape) : Config := ⟨block 1 (block 6 Y), R, .D⟩
/-- The head at the right end of the wall T: the tape `T 0 1 1`, state E on the first blank cell. -/
def atEnd (T : Tape) : Config := ⟨block 2 T, blank, .E⟩

/-- When the value c+1 right of the wall T has been read, the head comes back out as `o`. -/
def Ret (T : Tape) (c : Nat) (o : Tape → Config) : Prop := ∀ R, Reach (inF T c R) (o R)

/-! ## Tape equalities -/

theorem ones4 (c : Nat) (T : Tape) : rep (4 * c) [true] T = rep c [true, true, true, true] T := by
  induction c with
  | zero => rfl
  | succ c ih => rw [show 4 * (c + 1) = 4 * c + 1 + 1 + 1 + 1 by omega]; simp [ih]

theorem alt2 (c : Nat) (T : Tape) : rep (2 * c) [true, false] T = rep c [true, false, true, false] T := by
  induction c with
  | zero => rfl
  | succ c ih => rw [show 2 * (c + 1) = 2 * c + 1 + 1 by omega]; simp [ih]

theorem in1 (c : Nat) (T : Tape) : cons true (rep c [true, true, true, true] T) = rep c [true, true, true, true] (cons true T) :=
  rep_rotate c [true] [true, true, true, true] [true, true, true, true] rfl T
theorem in2 (c : Nat) (T : Tape) :
    cons true (cons false (rep c [true, false, true, false] T)) = rep c [true, false, true, false] (cons true (cons false T)) :=
  rep_rotate c [true, false] [true, false, true, false] [true, false, true, false] rfl T
theorem in3 (c : Nat) (T : Tape) : cons true (rep c [false, true, false, true] T) = rep c [true, false, true, false] (cons true T) :=
  rep_rotate c [true] [false, true, false, true] [true, false, true, false] rfl T

theorem in4 (c : Nat) (T : Tape) :
    cons true (cons false (rep c [false, false, true, false] T)) = rep c [true, false, false, false] (cons true (cons false T)) :=
  rep_rotate c [true, false] [false, false, true, false] [true, false, false, false] rfl T
theorem in5 (c : Nat) (T : Tape) : cons true (cons false (cons false (rep c [false, true, false, false] T))) =
    rep c [true, false, false, false] (cons true (cons false (cons false T))) :=
  rep_rotate c [true, false, false] [false, true, false, false] [true, false, false, false] rfl T

theorem in6 (c : Nat) (T : Tape) : cons true (cons false (cons false (cons false (rep c [true, false, false, false] T)))) =
    rep c [true, false, false, false] (cons true (cons false (cons false (cons false T)))) :=
  rep_rotate c [true, false, false, false] [true, false, false, false] [true, false, false, false] rfl T

theorem inF_one (T : Tape) : inF (cons true T) = fun c R =>
    ⟨T, cons true (app [false, false, true, false, false, true] (rep c [true, false, false, false] (app [true, false, false, true] R))), .E⟩ := rfl
theorem blank_zero : blank 0 = false := rfl
theorem block_one (T : Tape) : block 1 T = cons true (cons false T) := rfl
theorem block_odd (n : Nat) (T : Tape) : block (4 * n + 1) T = cons true (ones (4 * n) (cons false T)) := rfl
theorem block_even (n : Nat) (T : Tape) : block (4 * n + 2) T = cons true (cons true (ones (4 * n) (cons false T))) := rfl

/-- Two ways to write the same configuration: repeats of 4 cells, with the fixed cells moved behind them. -/
macro "tape_eq" : tactic => `(tactic|
  (try simp only [block_one, block_odd, block_even, inF_one]
   try simp only [outD, outB, outM, atEnd, block, ones, inF, tail_blank, blank_zero, cons_false_blank, lones, tail_cons, cons_zero, ones4, alt2, rep_add, Nat.mul_add,
    Nat.mul_one, Nat.reduceMul, rep_succ, rep_zero, app_cons, app_nil, in1, in2, in3, in4, in5, in6]))

/-- A piece of `Pieces.lean`, read with the blocks written as above. -/
theorem Reach.cast {n : Nat} {a b a' b' : Config} (h : steps n a = some b) (hn : 0 < n) (ha : a' = a) (hb : b' = b) :
    Reach a' b' := by subst ha hb; exact Reach.of h hn

/-- Close a goal `Reach _ _` with a piece. -/
macro "piece " t:term : tactic => `(tactic| exact Reach.cast $t (by omega) (by tape_eq) (by tape_eq))

/-! ## The turning points -/

/-- **Merge.** `a 0* 0 c`: the block on the left takes the 4c cells of the value read. -/
theorem ret_merge (T : Tape) (c : Nat) :
    Ret (block 1 (block 1 (cons true T))) c (outD (ones (4 * (c + 1)) (cons true T))) := fun R => by
  piece turn_merge c T R

/-- Merge at the left end: `0* 0 c` gives the block `[4c]`. -/
theorem ret_merge_blank (c : Nat) : Ret (block 1 (block 1 blank)) c (outD (ones (4 * (c + 1)) blank)) := fun R => by
  piece turn_merge_blank c R

/-- **Shift.** `a 0 b* c` gives a+1, 2b-1 zeros, c-1. -/
theorem ret_shift (T : Tape) (b c : Nat) :
    Ret (block (4 * (b + 1) + 1) (block 1 (cons true T))) c
      (outD (block (4 * c + 1) (lones (2 * b + 1) (ones 4 (cons true T))))) := fun R => by
  piece turn_shift b c T R

/-- Shift at the left end: `0 b* c` gives the block `[4]`, 2b-1 zeros, c-1. -/
theorem ret_shift_blank (b c : Nat) :
    Ret (block (4 * (b + 1) + 1) (block 1 blank)) c (outD (block (4 * c + 1) (lones (2 * b + 1) (ones 4 blank)))) := fun R => by
  piece turn_shift_blank b c R

/-- **Marker step.** `x <S>* c` gives `<x>`, 2S zeros, c-1: the block on the left grows by one cell. -/
theorem ret_marker (T : Tape) (s c : Nat) :
    Ret (block (4 * s + 2) (cons true T)) c (outD (block (4 * c + 1) (lones (2 * s) (cons true (cons true T))))) := fun R => by
  cases s with
  | zero => piece turn_marker0 c T R
  | succ s => piece turn_marker c s T R

/-- What a flip makes of a separator and the value c+1: `1 0` and c pairs `0 0`, up to the final `<0>`. -/
def flip1 (c : Nat) (W : Tape) : Tape := lones (2 * c + 1) (block 5 W)

/-- **Flip**, at the left end of the tape. -/
theorem ret_flip (c : Nat) : Ret (block 1 blank) c (outB (flip1 c (block 1 blank))) := fun R => by
  unfold flip1; piece turn_blank c R

/-- Flip at a block `[4k+4]` at the left end: 2k+3 zeros in front. -/
theorem ret_flip_block (k c : Nat) :
    Ret (block 1 (ones (4 * (k + 1)) blank)) c (outB (flip1 c (lones (2 * k + 3) blank))) := fun R => by
  unfold flip1; piece turn_block c k R

/-- Flip at a block `[4]` with a value next to it: `0 0 0 <1> 0`, c pairs `0 0`; this is how a marker is born. -/
theorem ret_flip_block4 (c : Nat) :
    Ret (ones 4 blank) c (outB (lones (2 * c + 1) (block 6 (lones 3 blank)))) := fun R => by
  piece turn_block4 c R

/-- Flip at a block `[4k+4]` inside the wall: `0 [4k+4] 0` becomes `<0>` and 2k+2 zeros. -/
theorem ret_flip_inner (T : Tape) (k c : Nat) :
    Ret (block 1 (block (4 * (k + 1)) (block 1 (cons true T)))) c (outB (flip1 c (lones (2 * k + 2) (block 2 (cons true T))))) := fun R => by
  unfold flip1; piece turn_inner c k T R

/-! ## What stands right of the turning point, in an ordinary bounce

Y is the wall the left part has become, as far as the last value that was read. -/

theorem eta {T : Tape} (h : T 0 = true) : T = cons true (tail T) := by
  funext n; cases n with
  | zero => exact h
  | succ n => rfl

/-- What is still to come after a value: `1 0 0 1 (1000)^c 1 0 0 1 R`, the value c+1. -/
def more (c : Nat) (R : Tape) : Tape :=
  app [true, false, false, true] (rep c [true, false, false, false] (app [true, false, false, true] R))

theorem outD_more (Y : Tape) (c : Nat) (R : Tape) : Reach (outD Y (more c R)) (outD (block (4 * (c + 1) + 1) (block 1 Y)) R) := by
  unfold more; piece outD_value c Y R

theorem in_value {T : Tape} (hT : T 0 = true) (z c : Nat) (R : Tape) :
    Reach (inF (block 1 (block (4 * (z + 1) + 1) T)) c R) (inF T z (more c R)) := by
  rw [eta hT]; unfold more; piece pass_value c z (tail T) R

/-- **A regular pair** c, 0 right of the turning point comes back as it was. -/
theorem ret_value {T Y : Tape} (hT : T 0 = true) {z : Nat} (h : Ret T z (outD Y)) (c : Nat) :
    Ret (block 1 (block (4 * (z + 1) + 1) T)) c (outD (block (4 * (c + 1) + 1) (block 1 Y))) := fun R =>
  (in_value hT z c R).trans ((h _).trans (outD_more Y c R))

/-- **Push.** `x b* c` with x at least 1 becomes `x 0 1`, 2b-1 zeros, c-1, and the head goes on to the left of x. -/
theorem ret_push {T Y : Tape} (hT : T 0 = true) {x : Nat} (h : Ret T x (outD Y)) (b c : Nat) :
    Ret (block (4 * (b + 1) + 1) (block (4 * (x + 1) + 1) T)) c
      (outD (block (4 * c + 1) (lones (2 * b + 1) (block 5 (block 1 Y))))) := fun R => by
  have p : Reach (inF (block (4 * (b + 1) + 1) (block (4 * (x + 1) + 1) T)) c R)
      (inF T x (rep (b + 1) [true, false, false, false] (more c R))) := by
    rw [eta hT]; unfold more; piece pass_push b c x (tail T) R
  refine (p.trans (h _)).trans ?_
  unfold more
  cases c with
  | zero => piece outD_push0 b Y R
  | succ c => piece outD_push b c Y R

/-! ## The marker

The marker `<S>` stands on a value place, with a separator on its right.  `v 0 <S> 0` is the block of 4v+1, a single 1,
the block of 4S+2 and a single 1. -/

/-- What is to come after a marker `<S>`. -/
def moreMark : Nat → Nat → Tape → Tape
  | 0, c, R => app [true, true, false, false, true] (rep c [true, false, false, false] (app [true, false, false, true] R))
  | s + 1, c, R => cons false (rep s [true, false, false, false] (app [true, false, false, true] (more c R)))

/-- The head passes `v 0 <S> 0`, for any v (0 included), and reads the value one larger than it is. -/
theorem in_marker {T : Tape} (hT : T 0 = true) (v s c : Nat) (R : Tape) :
    Reach (inF (block 1 (block (4 * s + 2) (block 1 (block (4 * v + 1) T)))) c R) (inF T v (moreMark s c R)) := by
  rw [eta hT]
  cases v with
  | zero =>
    cases s with
    | zero => unfold moreMark; piece pass_zero_marker0 c (tail T) R
    | succ s => unfold moreMark more; piece pass_zero_marker c s (tail T) R
  | succ v =>
    cases s with
    | zero => unfold moreMark; piece pass_marker0 c v (tail T) R
    | succ s => unfold moreMark more; piece pass_marker c s v (tail T) R

/-- **At the marker**, whatever form o₁ the left part comes back in: the value v before the marker counts one more when it
is read, the left part makes its bounce, and the marker is passed (the `mark…` lemmas below). -/
theorem ret_at_marker {T : Tape} (hT : T 0 = true) {v s c : Nat} {o₁ o₂ : Tape → Config} (h : Ret T v o₁)
    (k : ∀ R, Reach (o₁ (moreMark s c R)) (o₂ R)) :
    Ret (block 1 (block (4 * s + 2) (block 1 (block (4 * v + 1) T)))) c o₂ := fun R =>
  (in_marker hT v s c R).trans ((h _).trans (k R))

/-- **Left bounce**, S at least 2: the last value of the left part grows by one more, then `0 0 0 <0> 0` and S-2 pairs `0 0`,
and the right part is flipped. -/
theorem markD_two (s c : Nat) (Y R : Tape) : Reach (outD Y (moreMark (s + 2) c R))
    (outB (flip1 c (lones (2 * s + 1) (block 2 (lones 3 (ones 4 Y))))) R) := by
  unfold moreMark more flip1; piece outD_marker c s Y R

/-- Left bounce, S = 1: `0 0 0 <1> 0` and c pairs `0 0`; the right part is flipped. -/
theorem markD_one (c : Nat) (Y R : Tape) : Reach (outD Y (moreMark 1 c R))
    (outB (lones (2 * c + 1) (block 6 (lones 3 (ones 4 Y)))) R) := by
  unfold moreMark more; piece outD_marker1 c Y R

/-- Left bounce, S = 0, before a value of at least 2: `0 0 <0>`, the value less 2, and the right part comes back as it was. -/
theorem markD_zero (c : Nat) (Y R : Tape) : Reach (outD Y (moreMark 0 (c + 1) R))
    (outD (block (4 * c + 1) (block 2 (lones 2 (ones 4 Y)))) R) := by
  unfold moreMark; piece outD_marker0' c Y R

/-- Left bounce, S = 0, before a value 1. -/
theorem markD_zero' (Y R : Tape) : Reach (outD Y (moreMark 0 0 R)) (outM (lones 3 (ones 4 Y)) R) := by
  unfold moreMark; piece outD_marker0 Y R

theorem outM_more (Y : Tape) (c : Nat) (R : Tape) : Reach (outM Y (more c R)) (outD (block (4 * (c + 1) + 2) Y) R) := by
  unfold more
  cases c with
  | zero => piece outM_value1 Y R
  | succ c => piece outM_value c Y R

/-- The next value c+1 goes into that marker, which becomes `<c+1>`. -/
theorem ret_marker_value {T Y : Tape} (hT : T 0 = true) {z : Nat} (h : Ret T z (outM Y)) (c : Nat) :
    Ret (block 1 (block (4 * (z + 1) + 1) T)) c (outD (block (4 * (c + 1) + 2) Y)) := fun R =>
  (in_value hT z c R).trans ((h _).trans (outM_more Y c R))

/-- What is to come after a marker `<S>` that has a value right before it, with no separator. -/
def moreBare : Nat → Nat → Tape → Tape
  | 0, c, R => app [false, false, true, true, false, false, true] (rep c [true, false, false, false] (app [true, false, false, true] R))
  | s + 1, c, R => app [false, false, false] (rep s [true, false, false, false] (app [true, false, false, true] (more c R)))

theorem in_bare {T : Tape} (hT : T 0 = true) (z s c : Nat) (R : Tape) :
    Reach (inF (block 1 (block (4 * s + 2) (block (4 * (z + 1) + 1) T))) c R) (inF T z (moreBare s c R)) := by
  rw [eta hT]
  cases s with
  | zero => unfold moreBare; piece pass_bare0 c z (tail T) R
  | succ s => unfold moreBare more; piece pass_bare c s z (tail T) R

theorem out_bare {Y : Tape} (hY : Y 0 = true) (s c : Nat) (R : Tape) :
    Reach (outD Y (moreBare s c R)) (inF (block 1 Y) 0 (moreMark s c R)) := by
  rw [eta hY]
  cases s with
  | zero => unfold moreBare moreMark; piece outD_bare0 c (tail Y) R
  | succ s => unfold moreBare moreMark more; piece outD_bare c s (tail Y) R

/-- **Marker with no separator before it**, `x <S> 0` with x = z+1: the left part makes one ordinary bounce as if x stood at its
end (h), and then a second one as if `0 0` stood before the marker (h', k). -/
theorem ret_bare {T Y : Tape} (hT : T 0 = true) (hY : Y 0 = true) {z s c : Nat} {o₁ o₂ : Tape → Config} (h : Ret T z (outD Y))
    (h' : Ret (block 1 Y) 0 o₁) (k : ∀ R, Reach (o₁ (moreMark s c R)) (o₂ R)) :
    Ret (block 1 (block (4 * s + 2) (block (4 * (z + 1) + 1) T))) c o₂ := fun R =>
  (in_bare hT z s c R).trans ((h _).trans ((out_bare hY s c R).trans ((h' _).trans (k R))))

/-! ## After a flip -/

theorem outB_more (Y : Tape) (c : Nat) (R : Tape) : Reach (outB Y (more c R)) (outB (flip1 c Y) R) := by
  unfold more flip1; piece outB_value c (cons true (cons false Y)) R

/-- **Flip of the right part**: a regular pair c, 0. -/
theorem ret_flip_value {T Y : Tape} (hT : T 0 = true) {z : Nat} (h : Ret T z (outB Y)) (c : Nat) :
    Ret (block 1 (block (4 * (z + 1) + 1) T)) c (outB (flip1 c Y)) := fun R =>
  (in_value hT z c R).trans ((h _).trans (outB_more Y c R))

/-- **Flip of a marker** `<S>`, S at least 1: `<0>`, one 0 and S-1 pairs `0 0`. -/
theorem markB_succ (s c : Nat) (Y R : Tape) : Reach (outB Y (moreMark (s + 1) c R))
    (outB (flip1 c (lones (2 * s + 1) (block 2 Y))) R) := by
  unfold moreMark more flip1
  cases s with
  | zero => piece outB_marker1 c (cons true (cons false Y)) R
  | succ s => piece outB_marker c s (cons true (cons false Y)) R

/-- Flip of a marker `<0>`: it becomes `<1>` and takes the 1 of the next value. -/
theorem markB_zero (c : Nat) (Y R : Tape) : Reach (outB Y (moreMark 0 c R)) (outB (lones (2 * c + 1) (block 6 Y)) R) := by
  unfold moreMark
  cases c with
  | zero => piece outB_marker0 (cons true (cons false Y)) R
  | succ c => piece outB_marker0' c (cons true (cons false Y)) R

/-- A flip that comes to `x <0>`: the marker and the next value c+1 become a block `[4c+4]`, and the bounce goes on as an
ordinary one. -/
theorem ret_flip_bare {T Y : Tape} (hT : T 0 = true) {z : Nat} (h : Ret T z (outB Y)) (c : Nat) :
    Ret (block 1 (block (4 * 0 + 2) (block (4 * (z + 1) + 1) T))) c (outD (block (4 * (c + 1)) Y)) := fun R =>
  (in_bare hT z 0 c R).trans ((h _).trans (by
    unfold moreBare
    cases c with
    | zero => piece outB_bare0 (cons true (cons false Y)) R
    | succ c => piece outB_bare0' c (cons true (cons false Y)) R))

/-- A flip of the wall `0` that comes to `1 <S>`, S at least 2: the wall `0 1 0 0 <0>`, then S-2, and an ordinary bounce. -/
theorem ret_first_bare (s c : Nat) : Ret (block 1 (block (4 * (s + 2) + 2) (block 5 (block 1 blank)))) c
    (outD (block (4 * (c + 1) + 1) (block 1 (block (4 * s + 1) (block 2 (lones 2 (block 5 (block 1 blank)))))))) := fun R =>
  (in_bare rfl 0 (s + 2) c R).trans ((ret_flip 0 _).trans (Reach.trans
    (by unfold moreBare more flip1; piece first_bare s (rep c [true, false, false, false] (app [true, false, false, true] R)))
    (outD_more (block (4 * s + 1) (block 2 (lones 2 (block 5 (block 1 blank))))) c R)))

/-- The same for `1 <1>`: the marker takes the next value, `0 1 0 0 0 <c+1>`. -/
theorem ret_first_bare1 (c : Nat) : Ret (block 1 (block (4 * 1 + 2) (block 5 (block 1 blank)))) c
    (outD (block (4 * (c + 1) + 2) (lones 3 (block 5 (block 1 blank))))) := fun R =>
  (in_bare rfl 0 1 c R).trans ((ret_flip 0 _).trans (Reach.trans
    (by unfold moreBare more flip1; piece first_bare1 (rep c [true, false, false, false] (app [true, false, false, true] R)))
    (outM_more (lones 3 (block 5 (block 1 blank))) c R)))

/-! ## The right end -/

theorem at_last {T : Tape} (hT : T 0 = true) (c : Nat) : Reach (atEnd (block (4 * (c + 1) + 1) T)) (inF T c blank) := by
  rw [eta hT]; piece start c (tail T)

theorem outD_blank (Y : Tape) : Reach (outD Y blank) (atEnd (block 5 (block 1 Y))) := by piece outD_end Y
theorem outM_blank (Y : Tape) : Reach (outM Y blank) (atEnd (block 6 Y)) := by piece outM_end Y
theorem outB_blank (Y : Tape) : Reach (outB Y blank) (atEnd (block 2 Y)) := by piece outB_end (cons true (cons false Y))

/-- **An ordinary bounce** appends `0 1`. -/
theorem bounce {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T c (outD Y)) :
    Reach (atEnd (block (4 * (c + 1) + 1) T)) (atEnd (block 5 (block 1 Y))) :=
  (at_last hT c).trans ((h _).trans (outD_blank Y))

/-- **A flip** leaves `<0>` at the end. -/
theorem flip_bounce {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T c (outB Y)) :
    Reach (atEnd (block (4 * (c + 1) + 1) T)) (atEnd (block 2 Y)) :=
  (at_last hT c).trans ((h _).trans (outB_blank Y))

/-- **End step.** `W 0 0` becomes `W 1`, for any tape W. -/
theorem end_step_row (T : Tape) : Reach (atEnd (block 1 (block 1 T))) (atEnd (block 5 T)) := by piece end_step T

/-- **Turn.** `W c 0 <0>` becomes what `W c+1` becomes, and then `0 0`. -/
theorem bounce_turn {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T (c + 1) (outD Y)) :
    Reach (atEnd (block 2 (block 1 (block (4 * (c + 1) + 1) T)))) (atEnd (lones 2 (block 5 (block 1 Y)))) := by
  refine Reach.trans (b := inF T (c + 1) (cons true blank)) ?_ ((h _).trans (by piece outD_turn Y))
  rw [eta hT]; piece start_turn c (tail T)

/-! ## Rows of the table, for whole walls

The regular part V of the wall is any list of values v ≥ 1 (here v-1), each with a separator 0. -/

/-- The values of V right of the wall T, each with a separator 0 after it. -/
def regular : List Nat → Tape → Tape
  | [], T => T
  | v :: V, T => regular V (block 1 (block (4 * (v + 1) + 1) T))
/-- The same with the separator before each value. -/
def regular' : List Nat → Tape → Tape
  | [], Y => Y
  | v :: V, Y => regular' V (block (4 * (v + 1) + 1) (block 1 Y))
/-- The flip of 0 and V: every value v with its separator becomes `1 0` and v-1 pairs `0 0`. -/
def flipped : List Nat → Tape → Tape
  | [], Y => Y
  | v :: V, Y => flipped V (flip1 v Y)

/-- An ordinary turning point next to the value c, with any regular part V c' behind it: V comes back as it was, and `0 1` is
appended. -/
theorem ordinary {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T c (outD Y)) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: V) T))) (atEnd (block 5 (block 1 (regular' (V ++ [c']) Y)))) := by
  induction V generalizing T Y c with
  | nil => exact bounce rfl (ret_value hT h c')
  | cons v V ih => exact ih rfl (ret_value hT h v)

/-- The same for a flip. -/
theorem flips {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T c (outB Y)) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: V) T))) (atEnd (block 2 (flipped (V ++ [c']) Y))) := by
  induction V generalizing T Y c with
  | nil => exact flip_bounce rfl (ret_flip_value hT h c')
  | cons v V ih => exact ih rfl (ret_flip_value hT h v)

/-- The same for a turn at the right end. -/
theorem ordinary_turn {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T c (outD Y)) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block 2 (block 1 (block (4 * (c' + 1) + 1) (regular (c :: V) T)))))
      (atEnd (lones 2 (block 5 (block 1 (regular' (V ++ [c' + 1]) Y))))) := by
  induction V generalizing T Y c with
  | nil => exact bounce_turn rfl (ret_value hT h (c' + 1))
  | cons v V ih => exact ih rfl (ret_value hT h v)

/-- **Merge**: `T 0* 0 c V` becomes `T+c V 0 1`, where `T+c` is T with its last block longer by 4c cells. -/
theorem merge_row (T : Tape) (c : Nat) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: V) (block 1 (block 1 (cons true T))))))
      (atEnd (block 5 (block 1 (regular' (V ++ [c']) (ones (4 * (c + 1)) (cons true T)))))) :=
  ordinary rfl (ret_merge T c) V c'

/-- **Shift**: `T 0 b* c V` becomes `T+1`, 2b-1 zeros, `c-1 V 0 1`. -/
theorem shift_row (T : Tape) (b c : Nat) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: V) (block (4 * (b + 1) + 1) (block 1 (cons true T))))))
      (atEnd (block 5 (block 1 (regular' (V ++ [c']) (block (4 * c + 1) (lones (2 * b + 1) (ones 4 (cons true T)))))))) :=
  ordinary rfl (ret_shift T b c) V c'

/-- **Marker step**: `T <S>* c V` becomes `T` with one more cell, 2S zeros, `c-1 V 0 1`. -/
theorem marker_row (T : Tape) (s c : Nat) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: V) (block (4 * s + 2) (cons true T)))))
      (atEnd (block 5 (block 1 (regular' (V ++ [c']) (block (4 * c + 1) (lones (2 * s) (cons true (cons true T)))))))) :=
  ordinary rfl (ret_marker T s c) V c'

/-- **Flip of a wall without a break**: `0 V` becomes `0`, then `1 0` and v-1 pairs `0 0` for every value v, then `<0>`. -/
theorem flip_row (c : Nat) (V : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: V) (block 1 blank))))
      (atEnd (block 2 (flipped (c :: V ++ [c']) (block 1 blank)))) :=
  flips rfl (ret_flip c) V c'

/-- **A left bounce**, as an example of how the parts fit: `T 0 0 a V v 0 <S> 0 c W c'` with S at least 2 and a merge in the left part. -/
theorem left_bounce_row (T : Tape) (a v s c : Nat) (W : List Nat) (c' : Nat) :
    Reach (atEnd (block (4 * (c' + 1) + 1) (regular (c :: W)
        (block 1 (block (4 * (s + 2) + 2) (block 1 (block (4 * v + 1) (block 1 (block (4 * (a + 1) + 1)
          (block 1 (block 1 (cons true T))))))))))))
      (atEnd (block 2 (flipped (c :: W ++ [c']) (lones (2 * s + 1) (block 2 (lones 3
        (block (4 * (v + 2) + 1) (block 1 (ones (4 * (a + 1)) (cons true T)))))))))) := by
  have h : Ret (block 1 (block (4 * (a + 1) + 1) (block 1 (block 1 (cons true T))))) v
      (outD (block (4 * (v + 1) + 1) (block 1 (ones (4 * (a + 1)) (cons true T))))) := ret_value rfl (ret_merge T a) v
  exact flips rfl (ret_at_marker rfl h (markD_two s c _)) W c'

end H36703
