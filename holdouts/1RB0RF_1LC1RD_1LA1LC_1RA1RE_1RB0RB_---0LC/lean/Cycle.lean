import Machine
import Sweep

/-! # 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC: the cycle at the left end

A halt needs a round trip that reaches the left end (`Sweep.lean`).  In the runs, the left end repeats every 436 visits.

* **Two rules** (`push_ok`, `pop_ok`, `srun_ok`).  In the bulk the machine is a stack machine: a list `S` of blocks,
  a tail `t`, a gap `r`, and a stack of frames `(j, r)`, each written `1^(3j+4) 0^(3r+2)` right of the gap.
  *Push*: `m :: x :: S, t, r+1` becomes `S, x+1, m` with the frame `(t, r)` on the stack.
  *Pop*: `S, t, 0` with the frame `(j, r)` on top becomes `0^j ++ (t+1) :: S, 0, r`.
* **The cycle** (`cycle`).  From the end word (block `1^9`, empty list, tail 1, gap 6, the 36 frames `endWord`), the
  machine runs 381 453 steps without looking further right, and leaves the list `settled` behind, whatever follows.
* **What would be enough** (`never_halts_of_returns`).  If every departure from `settled` comes back to `endWord`, the
  machine never halts.
* **It is not automatic** (`escape`).  There is a tape that starts with `endWord` and whose next arrival at the left end has another
  word.  So the cycle alone does not decide the machine: a proof must also use what the run writes further right.

Kernel only.
-/

namespace H103931

open TM

/-! ## The stack machine -/

/-- Frames of the stack, the top one first: `1^(3j+4) 0^(3r+2)`. -/
def frames : List (Nat × Nat) → Tape → Tape
  | [], X => X
  | (j, r) :: fr, X => rep (3 * j + 4) [true] (rep (3 * r + 2) [false] (frames fr X))

/-- The left end: the block `1^9` behind its separator. -/
def E9 : Tape := cons false (rep 9 [true] blank)

structure SCfg where
  S : List Nat
  t : Nat
  r : Nat
  fr : List (Nat × Nat)
  deriving DecidableEq

/-- The tape of a stack configuration, with `X` right of the known frames. -/
def SCfg.cfg (c : SCfg) (X : Tape) : Config :=
  ⟨rep (3 * c.t + 1) [true] (encR c.S E9), rep (3 * c.r + 2) [false] (frames c.fr X), .D⟩

/-- One rule; `none` when the left end or the end of the known frames is reached. -/
def sstep : SCfg → Option SCfg
  | ⟨m :: x :: S, t, r + 1, fr⟩ => some ⟨S, x + 1, m, (t, r) :: fr⟩
  | ⟨S, t, 0, (j, r) :: fr⟩ => some ⟨zeros j ++ (t + 1) :: S, 0, r, fr⟩
  | _ => none

def srun : Nat → SCfg → Option SCfg
  | 0, c => some c
  | n + 1, c => match sstep c with
    | none => none
    | some c' => srun n c'

theorem push_ok (m x : Nat) (S : List Nat) (t r : Nat) (fr : List (Nat × Nat)) (X : Tape) :
    steps (15 + 9 * m + 3 * t) (SCfg.cfg ⟨m :: x :: S, t, r + 1, fr⟩ X) =
      some (SCfg.cfg ⟨S, x + 1, m, (t, r) :: fr⟩ X) := by
  have h := descent m x t (encR S E9) (rep (3 * r + 2) [false] (frames fr X))
  rw [← gap_split] at h
  exact h

theorem pop_ok (S : List Nat) (t j r : Nat) (fr : List (Nat × Nat)) (X : Tape) :
    steps (6 + 3 * j) (SCfg.cfg ⟨S, t, 0, (j, r) :: fr⟩ X) =
      some (SCfg.cfg ⟨zeros j ++ (t + 1) :: S, 0, r, fr⟩ X) := by
  have h := finalize t j (encR S E9) (rep (3 * r + 2) [false] (frames fr X))
  have e : encR (zeros j ++ [t + 1]) (encR S E9) = encR (zeros j ++ (t + 1) :: S) E9 := by
    rw [encR_zeros, encR_zeros]; rfl
  rw [e] at h
  exact h

theorem sstep_ok {c c' : SCfg} (h : sstep c = some c') (X : Tape) :
    ∃ k, 0 < k ∧ steps k (c.cfg X) = some (c'.cfg X) := by
  unfold sstep at h
  split at h
  · cases h; exact ⟨_, by omega, push_ok ..⟩
  · cases h; exact ⟨_, by omega, pop_ok ..⟩
  · cases h

theorem srun_ok : ∀ (n : Nat) {c c' : SCfg}, srun n c = some c' → ∀ X : Tape,
    ∃ k, n ≤ k ∧ steps k (c.cfg X) = some (c'.cfg X)
  | 0, _, _, h, _ => by cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | n + 1, c, c', h, X => by
    unfold srun at h
    split at h
    · cases h
    · rename_i c1 h1
      obtain ⟨a, ha, ha'⟩ := sstep_ok h1 X
      obtain ⟨b, hb, hb'⟩ := srun_ok n h X
      exact ⟨a + b, by omega, steps_seq trans ha' hb'⟩

/-! ## Runs that do not look past a known word -/

/-- `n` steps on a blank left side and a known right word; `none` if the head leaves the word or the machine halts. -/
def wrun : Nat → List Bool → List Bool → St → Option (List Bool × List Bool × St)
  | 0, l, r, q => some (l, r, q)
  | _ + 1, _, [], _ => none
  | n + 1, l, b :: r, q => match trans q b with
    | none => none
    | some (w, .R, s) => wrun n (w :: l) r s
    | some (w, .L, s) => match l with
      | [] => wrun n [] (false :: w :: r) s
      | a :: l => wrun n l (a :: w :: r) s

theorem wrun_ok : ∀ (n : Nat) {l r : List Bool} {q : St} {l' r' : List Bool} {q' : St},
    wrun n l r q = some (l', r', q') → ∀ X : Tape,
      steps n ⟨app l blank, app r X, q⟩ = some ⟨app l' blank, app r' X, q'⟩
  | 0, _, _, _, _, _, _, h, _ => by cases h; rfl
  | n + 1, l, [], q, _, _, _, h, _ => by simp [wrun] at h
  | n + 1, l, b :: r, q, l', r', q', h, X => by
    unfold wrun at h
    have key : ∀ c, step ⟨app l blank, app (b :: r) X, q⟩ = some c →
        steps (n + 1) ⟨app l blank, app (b :: r) X, q⟩ = steps n c := by
      intro c hc; exact steps_succ_of_step trans n hc
    cases e : trans q b with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨w, d, s⟩ := p
      rw [e] at h
      cases d with
      | R =>
        rw [key ⟨app (w :: l) blank, app r X, s⟩ (by simp [step, TM.step, e])]
        exact wrun_ok n h X
      | L =>
        cases l with
        | nil =>
          rw [key ⟨app [] blank, app (false :: w :: r) X, s⟩ (by simp [step, TM.step, e]; exact ⟨rfl, rfl⟩)]
          exact wrun_ok n h X
        | cons a l =>
          rw [key ⟨app l blank, app (a :: w :: r) X, s⟩ (by simp [step, TM.step, e])]
          exact wrun_ok n h X

/-! ## The cycle -/

/-- The 36 frames next to the left end at every return of the cycle. -/
def endWord : List (Nat × Nat) :=
  [(3, 0), (0, 3), (0, 1), (0, 1), (1, 3), (5, 2), (0, 1), (0, 0), (0, 1), (4, 2), (4, 3), (0, 0), (0, 0), (0,
   0), (0, 0), (0, 1), (1, 1), (1, 0), (1, 0), (2, 0), (0, 0), (4, 0), (2, 3), (0, 2), (2, 0), (3, 0), (0, 0),
   (1, 0), (1, 5), (1, 0), (1, 5), (5, 2), (0, 0), (0, 1), (0, 1), (1, 0)]

/-- The list the cycle leaves behind (nearest the head first). -/
def settled : List Nat :=
  [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 1, 1, 6, 3, 0, 0, 0, 1,
   2, 1, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 3, 0, 2, 0, 0, 2, 1, 3, 1, 0, 0, 0, 3, 1, 1, 1, 0, 2, 1,
   0, 0, 0, 0, 1, 3, 2, 0, 0, 1, 0, 3, 1, 0, 4, 3, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 2, 1, 1,
   3, 1, 1, 4, 0, 0, 4, 1, 1, 1, 0, 3, 0, 0, 3, 1, 0, 2, 3, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 2,
   0, 0, 2, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 1, 2, 0, 0, 0, 6, 1, 0, 1, 2, 1, 0, 2, 0, 2,
   0, 1, 1, 0, 0, 1, 2, 3, 2, 2, 0, 0, 0, 4, 0, 0, 0, 1, 3, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 3, 0, 2, 0, 0, 1, 3,
   0, 0, 1, 1, 0, 0, 0, 3, 5, 1, 0, 2, 2, 2, 0, 4, 1, 0, 1, 2, 4, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 4, 0,
   4, 0, 0, 0, 0, 0, 3, 1, 1, 0, 0, 2, 0]

def ones (n : Nat) : List Bool := List.replicate n true
def zers (n : Nat) : List Bool := List.replicate n false

theorem app_ones (n : Nat) (X : Tape) : app (ones n) X = rep n [true] X := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (app (ones n) X) = _; rw [ih]; rfl

theorem app_zers (n : Nat) (X : Tape) : app (zers n) X = rep n [false] X := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (app (zers n) X) = _; rw [ih]; rfl

def encRL : List Nat → List Bool
  | [] => false :: ones 9
  | k :: S => false :: (ones (3 * k + 2) ++ encRL S)

theorem app_encRL : ∀ S, app (encRL S) blank = encR S E9
  | [] => by show cons false (app (ones 9) blank) = _; rw [app_ones]; rfl
  | k :: S => by
    show cons false (app (ones (3 * k + 2) ++ encRL S) blank) = blk k (encR S E9)
    rw [← app_app, app_ones, app_encRL S]; rfl

def framesL : List (Nat × Nat) → List Bool
  | [] => []
  | (j, r) :: fr => ones (3 * j + 4) ++ (zers (3 * r + 2) ++ framesL fr)

theorem app_framesL : ∀ fr X, app (framesL fr) X = frames fr X
  | [], _ => rfl
  | (j, r) :: fr, X => by
    show app (ones (3 * j + 4) ++ (zers (3 * r + 2) ++ framesL fr)) X = _
    rw [← app_app, ← app_app, app_ones, app_zers, app_framesL fr X]; rfl

theorem frames_append : ∀ a b X, frames (a ++ b) X = frames a (frames b X)
  | [], _, _ => rfl
  | (j, r) :: a, b, X => by
    show rep _ _ (rep _ _ (frames (a ++ b) X)) = _; rw [frames_append a b X]; rfl

/-- The window run of the cycle, evaluated by the kernel. -/
theorem cycle_window : wrun 381453 (ones 4 ++ encRL []) (zers 20 ++ (framesL endWord ++ ones 4)) .D =
    some (true :: encRL settled, [], .D) := by
  decide +kernel

/-- **The cycle.**  From the end word, followed by any frame `(0, r)` and any tape after it, the machine makes
the whole cycle at the left end without halting and leaves `settled`. -/
theorem cycle (r : Nat) (fr : List (Nat × Nat)) (X : Tape) :
    steps 381453 (SCfg.cfg ⟨[], 1, 6, endWord ++ (0, r) :: fr⟩ X) = some (SCfg.cfg ⟨settled, 0, r, fr⟩ X) := by
  have h := wrun_ok _ cycle_window (rep (3 * r + 2) [false] (frames fr X))
  rw [← app_app, ← app_app, ← app_app, app_ones, app_ones, app_zers, app_framesL, app_encRL] at h
  show steps _ ⟨_, rep 20 [false] (frames (endWord ++ (0, r) :: fr) X), _⟩ = _
  rw [frames_append]
  refine h.trans ?_
  show some (⟨cons true (app (encRL settled) blank), _, _⟩ : Config) = _
  rw [app_encRL]; rfl

/-! ## What would be enough, and why it is not automatic -/

/-- If every departure from `settled` comes back to the end word, the machine never halts: `T i` is the tape right
of the first two `0`s of the gap at the `i`-th departure. -/
theorem never_halts_of_returns (T : Nat → Tape)
    (h : ∀ i, ∃ k, steps k ⟨cons true (encR settled E9), rep 2 [false] (T i), .D⟩ =
      some ⟨rep 4 [true] (encR [] E9), rep 20 [false] (frames endWord (rep 4 [true] (rep 2 [false] (T (i + 1))))), .D⟩) :
    ¬ Halts trans ⟨cons true (encR settled E9), rep 2 [false] (T 0), .D⟩ := by
  have one : ∀ i, ∃ k, 0 < k ∧ steps k ⟨cons true (encR settled E9), rep 2 [false] (T i), .D⟩ =
      some ⟨cons true (encR settled E9), rep 2 [false] (T (i + 1)), .D⟩ := by
    intro i
    obtain ⟨k, hk⟩ := h i
    have c := cycle 0 [] (T (i + 1))
    have c' : steps 381453 ⟨rep 4 [true] (encR [] E9),
        rep 20 [false] (frames endWord (rep 4 [true] (rep 2 [false] (T (i + 1))))), .D⟩ =
        some ⟨cons true (encR settled E9), rep 2 [false] (T (i + 1)), .D⟩ := by
      have e : frames (endWord ++ [(0, 0)]) (T (i + 1)) =
          frames endWord (rep 4 [true] (rep 2 [false] (T (i + 1)))) := by rw [frames_append]; rfl
      rw [← e]; exact c
    exact ⟨_, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left _ k), steps_seq trans hk c'⟩
  have many : ∀ n, ∃ m, n ≤ m ∧ ∃ i, steps m ⟨cons true (encR settled E9), rep 2 [false] (T 0), .D⟩ =
      some ⟨cons true (encR settled E9), rep 2 [false] (T i), .D⟩ := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, 0, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm, i, hi⟩ := ih
      obtain ⟨k, hk, hk'⟩ := one i
      exact ⟨m + k, by omega, i + 1, steps_seq trans hi hk'⟩
  apply not_halts_of_forall
  intro n
  obtain ⟨m, hm, i, hi⟩ := many n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  cases e : steps n (⟨cons true (encR settled E9), rep 2 [false] (T 0), .D⟩ : Config) with
  | some c => exact ⟨c, e⟩
  | none =>
    exfalso
    have := steps_le trans hi
    rw [show TM.steps trans n _ = none from e] at this
    simp at this

/-- Frames that lead out of the cycle. -/
def exitWord : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 1), (0, 0), (0, 0), (0, 1), (3, 1), (1, 1), (3, 0), (0, 1), (1, 1), (2, 2), (1, 2), (2,
   1), (2, 0), (1, 0), (5, 0), (0, 1), (1, 0), (3, 1), (1, 0), (0, 0), (1, 0), (0, 1), (0, 2), (2, 2), (0, 0),
   (0, 3), (0, 0), (0, 0), (2, 0), (0, 0), (0, 1), (0, 0), (1, 0), (0, 0), (1, 1), (2, 0), (2, 1), (1, 0), (0,
   0), (2, 0), (0, 2), (0, 2), (0, 1), (0, 0), (0, 7), (0, 1), (2, 3), (0, 0), (0, 0), (0, 0), (3, 0), (1, 2),
   (3, 2), (5, 1), (0, 0), (3, 0), (0, 0), (1, 1), (0, 3), (1, 0), (0, 1), (0, 2), (0, 0), (1, 0), (1, 3), (0,
   1), (1, 0), (1, 1), (0, 2), (2, 0), (0, 0), (0, 1), (2, 0), (0, 2), (2, 2), (2, 3), (0, 5), (1, 2), (0, 0),
   (1, 0), (0, 1), (0, 2), (0, 1), (1, 2)]

/-- The end word at the next arrival: it differs from `endWord` in the fifth frame. -/
def otherWord : List (Nat × Nat) :=
  [(3, 0), (0, 3), (0, 1), (0, 1), (1, 7), (0, 1), (0, 0), (2, 3), (0, 1), (0, 1), (3, 0), (1, 0), (9, 3), (0,
   0), (2, 3), (2, 5), (2, 0), (3, 0), (0, 4), (1, 5), (0, 3), (0, 0), (1, 2), (2, 0), (0, 1), (0, 0), (0, 0),
   (1, 4), (1, 1), (1, 0), (0, 1), (0, 3), (0, 2), (0, 13), (0, 1), (0, 0), (0, 1), (2, 1), (1, 0), (0, 1), (0,
   1), (0, 1), (0, 0), (0, 0), (1, 0), (0, 0), (2, 1), (1, 2), (1, 0), (0, 0), (2, 0), (0, 0), (0, 6), (1, 2),
   (0, 0), (0, 3), (1, 0), (0, 1), (0, 2), (1, 2), (0, 2), (0, 0), (0, 1), (2, 0), (1, 1), (0, 1), (2, 2), (1,
   0), (0, 0), (3, 1), (0, 0), (1, 1), (2, 1), (1, 0), (2, 2), (0, 0), (0, 1), (1, 1), (1, 0), (4, 0), (1, 0),
   (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 3), (0, 2), (0, 0), (1, 0), (1, 0), (1, 0), (0, 5), (0, 1), (0,
   1), (0, 0), (6, 0), (0, 2), (3, 0), (0, 0), (0, 0), (3, 0), (2, 0), (3, 1), (4, 0), (0, 0), (0, 0), (1, 5),
   (10, 0), (0, 3), (0, 6), (0, 0), (2, 1), (0, 0), (0, 0), (2, 1), (3, 1), (1, 2), (0, 3), (0, 0), (0, 1), (1,
   1), (0, 1), (2, 1), (2, 3), (0, 3), (0, 0), (0, 3), (1, 1), (1, 1), (0, 1), (4, 0), (1, 4), (1, 0), (0, 0),
   (0, 2), (2, 1), (0, 0), (0, 0), (2, 2), (0, 5), (0, 3), (1, 0), (0, 4), (0, 0), (1, 0), (0, 0), (2, 2), (1,
   1), (1, 2), (0, 0), (0, 1), (0, 0), (2, 1), (0, 2), (3, 5), (1, 2), (0, 0), (1, 0), (0, 0), (1, 0), (2, 0),
   (5, 1), (0, 3), (0, 0), (1, 2), (0, 2), (1, 0), (0, 1), (0, 1), (7, 4), (1, 1), (0, 1), (1, 2), (0, 0), (0,
   1), (1, 0), (6, 0), (1, 1), (4, 2), (0, 0), (0, 2), (2, 1), (0, 2), (0, 0), (2, 0), (1, 0), (3, 5), (5, 1),
   (0, 3), (0, 0), (0, 0), (0, 1), (0, 3), (0, 7), (1, 0), (0, 1), (3, 1), (0, 0), (0, 0)]

theorem exit_run : srun 35144 ⟨settled, 0, 0, exitWord⟩ = some ⟨[], 1, 6, otherWord⟩ := by decide +kernel

theorem otherWord_ne : otherWord.take 4 = endWord.take 4 ∧ otherWord[4]? = some (1, 7) ∧ endWord[4]? = some (1, 3) := by
  decide

/-- **The cycle can be left.**  With `exitWord` after the end word (and any tape after that) the machine makes the
cycle, and its next arrival at the left end has `otherWord` there instead of `endWord`. -/
theorem escape (X : Tape) : ∃ k, steps k (SCfg.cfg ⟨[], 1, 6, endWord ++ (0, 0) :: exitWord⟩ X) =
    some (SCfg.cfg ⟨[], 1, 6, otherWord⟩ X) := by
  obtain ⟨k, _, hk⟩ := srun_ok _ exit_run X
  exact ⟨_, steps_seq trans (cycle 0 exitWord X) hk⟩

end H103931
