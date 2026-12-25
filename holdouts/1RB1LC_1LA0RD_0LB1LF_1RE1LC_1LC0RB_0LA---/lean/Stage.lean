import Machine

/-! # The stage map of 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---, for every prefix

Between two sweeps the tape is a run of blocks `001` with the head right of it, and a word `Y` on the other side (`Hub m t Y`:
the head in D on the first cell of `Y`, `m` blocks to its left, `t` one of two forms of the left end).  From there:

* A visit (`Visit Y c d Y'`) uses `c` blocks, leaves `d` blocks and `Y'` instead of `Y`, and sends the head left in state C.
  It never reads what lies beyond the `c` blocks.
* The sweep to the left end and back (`sweep`) changes nothing but the form of the left end, and puts a 0 in front of `Y'`.
  So as long as there are enough blocks, the run is a map on the word right of the head alone.
* If a visit ends with the head on a block in the other phase (`Conv Y c d X`), the head turns all `m` blocks into 1s and starts a
  new run of blocks at the left end (`conv_run`).  Every trip then turns two of these 1s into one more block (`eat`).

One stage goes from one conversion to the next (`Knee m t X`: `m` blocks to convert, the word `X` right of them).  The main
block goes from `m` to `(3m + 3 - j) / 2` blocks, where `j` = 1 or 2 is the number of 1s left over, and only `j`
reaches `X`: `knee_run`.  The visits after that are a finite object about `X` and `j` (`Climb`).  `stage_run` puts this together
for every tape `X` and every `m` large enough.  All proofs are by the kernel. -/

namespace H65944

open TM

/-! ## Runs and blocks -/

/-- `c` runs to `c'` in some number of steps. -/
def Rch (c c' : Config) : Prop := ∃ t, steps t c = some c'

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨t, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨_, steps_seq H65944.trans h h'⟩

/-- A block of `n` 1s in front of the tape `X`. -/
def ones (n : Nat) (X : Tape) : Tape := rep n [true] X

theorem ones_succ (n : Nat) (X : Tape) : ones (n + 1) X = cons true (ones n X) := rfl

theorem ones_three (k : Nat) (X : Tape) : ones (3 * k) X = rep k [true, true, true] X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ones (3 * k + 1 + 1 + 1) X = _
    rw [ones_succ, ones_succ, ones_succ, ih]; rfl

/-- `m` blocks `001` (read from the head to the left) in front of the tape `T`. -/
abbrev blk (m : Nat) (T : Tape) : Tape := rep m [false, false, true] T

/-- The two forms of the left end. -/
def tl : Bool → Tape
  | false => blank
  | true => cons false (cons true blank)

/-- The head in D has just come from the left: `L` left of it, `Y` right of it. -/
abbrev atY (L Y : Tape) : Config := ⟨L, Y, .D⟩

/-- The head in C goes left: it is on the first cell of `L`, with `Y` behind it. -/
def goL (L Y : Tape) : Config := ⟨tail L, cons (L 0) Y, .C⟩

/-- `m` blocks, left end `t`, the head in D on the first cell of `Y`. -/
abbrev Hub (m : Nat) (t : Bool) (Y : Tape) : Config := atY (blk m (tl t)) Y

/-- `m` blocks that the head in C is about to convert, `X` behind it. -/
abbrev Knee (m : Nat) (t : Bool) (X : Tape) : Config := goL (cons true (blk m (tl t))) X

/-! ## Sweeps -/

theorem left_blocks (m : Nat) (L Y : Tape) : Rch (goL (blk m L) Y) (goL L (rep m [true, true, false] Y)) := by
  induction m generalizing Y with
  | zero => exact Rch.refl _
  | succ m ih =>
    have h : Rch (goL (blk (m + 1) L) Y) (goL (blk m L) (app [true, true, false] Y)) := ⟨3, rfl⟩
    have h2 := ih (app [true, true, false] Y)
    rw [rep_app_comm] at h2
    exact h.trans h2

theorem right_blocks (m : Nat) (L Y : Tape) : Rch (atY L (rep m [false, true, true] Y)) (atY (blk m L) Y) :=
  ⟨m * 3, cross_r trans (s := 3) (q := .D) (u := []) (w := [false, true, true]) (v := [false, false, true])
    (fun _ _ => rfl) m L Y⟩

/-- **The trip to the left end and back**: the form of the left end flips, `Y` gets a 0 in front. -/
theorem sweep (m : Nat) (t : Bool) (Y : Tape) : Rch (goL (blk m (tl t)) Y) (Hub m (!t) (cons false Y)) := by
  refine (left_blocks m (tl t) Y).trans ?_
  have e : cons false (rep m [true, true, false] Y) = rep m [false, true, true] (cons false Y) :=
    rep_rotate m [false] [true, true, false] [false, true, true] rfl Y
  refine Rch.trans ?_ (right_blocks m (tl !t) (cons false Y))
  rw [← e]
  cases t with
  | false => exact ⟨4, rfl⟩
  | true =>
    have h : Rch (goL (tl true) (rep m [true, true, false] Y))
        (atY (cons false blank) (cons false (rep m [true, true, false] Y))) := ⟨2, rfl⟩
    rw [cons_false_blank] at h; exact h

/-! ## Conversion and the 1s that are left -/

theorem conv_blocks (m : Nat) (L X : Tape) : ∃ t, steps t (goL (rep m [true, false, false] L) X) =
    some (goL L (rep m [true, true, true] X)) := by
  induction m generalizing X with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    have h : steps 5 (goL (rep (m + 1) [true, false, false] L) X) =
        some (goL (rep m [true, false, false] L) (app [true, true, true] X)) := rfl
    obtain ⟨t, h2⟩ := ih (app [true, true, true] X)
    rw [rep_app_comm] at h2
    exact ⟨_, steps_seq trans h h2⟩

/-- Every trip makes one more block of two 1s. -/
theorem eat (i : Nat) : ∀ (a : Nat) (t : Bool) (k : Nat) (X : Tape), ∃ t',
    Rch (Hub a t (cons false (ones (k + 1 + 2 * i) X))) (Hub (a + i) t' (cons false (ones (k + 1) X))) := by
  induction i with
  | zero => intro a t k X; exact ⟨t, Rch.refl _⟩
  | succ i ih =>
    intro a t k X
    have h : Rch (Hub a t (cons false (ones (k + 1 + 2 * (i + 1)) X)))
        (goL (blk (a + 1) (tl t)) (ones (k + 2 * i + 1) X)) := by
      rw [show k + 1 + 2 * (i + 1) = k + 2 * i + 1 + 1 + 1 by omega]
      exact ⟨4, rfl⟩
    obtain ⟨t', h2⟩ := ih (a + 1) (!t) k X
    refine ⟨t', h.trans ((sweep (a + 1) t _).trans ?_)⟩
    rw [show a + (i + 1) = a + 1 + i by omega, show k + 2 * i + 1 = k + 1 + 2 * i by omega]
    exact h2

/-- **The first part of a stage.**  `m` blocks are converted and rebuilt as `n` blocks with `2n + j = 3m + 3`; of the main
block only `j`, 1 or 2, is left in front of `X`. -/
theorem knee_run (m : Nat) (t : Bool) (X : Tape) (h3 : 3 ≤ m) {j : Nat} (hj : j = 1 ∨ j = 2) {n : Nat}
    (hn : 2 * n + j = 3 * m + 3) :
    ∃ (t' : Bool) (u : Nat), 0 < u ∧ steps u (Knee m t X) = some (Hub n t' (cons false (ones j X))) := by
  have e : cons true (blk m (tl t)) = rep m [true, false, false] (cons true (tl t)) :=
    rep_rotate m [true] [false, false, true] [true, false, false] rfl (tl t)
  obtain ⟨u, hu⟩ := conv_blocks m (cons true (tl t)) X
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  cases t with
  | false =>
    have h : steps 9 (goL (cons true (tl false)) (rep m [true, true, true] X)) =
        some (Hub 0 true (cons false (ones (3 * m + 3) X))) := by
      rw [show 3 * m + 3 = 3 * m + 1 + 1 + 1 by omega, ones_succ, ones_succ, ones_succ, ones_three]; rfl
    obtain ⟨t', v, hv⟩ := eat n 0 true k X
    refine ⟨t', u + 9 + v, by omega, ?_⟩
    · rw [Knee, e]
      refine steps_seq trans (steps_seq trans hu h) ?_
      rw [show 3 * m + 3 = k + 1 + 2 * n by omega]
      rw [Nat.zero_add] at hv; exact hv
  | true =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 3 := ⟨m - 3, by omega⟩
    have h : steps 27 (goL (cons true (tl true)) (rep (q + 3) [true, true, true] X)) =
        some (Hub 2 false (cons false (ones (3 * (q + 3) - 1) X))) := by
      rw [show 3 * (q + 3) - 1 = 3 * q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      simp only [ones_succ, ones_three]; rfl
    obtain ⟨t', v, hv⟩ := eat (n - 2) 2 false k X
    refine ⟨t', u + 27 + v, by omega, ?_⟩
    · rw [Knee, e]
      refine steps_seq trans (steps_seq trans hu h) ?_
      rw [show 3 * (q + 3) - 1 = k + 1 + 2 * (n - 2) by omega]
      rw [show 2 + (n - 2) = n by omega] at hv; exact hv

/-! ## Visits -/

/-- The word `Y`, visited from the left, becomes `Y'`: `c` blocks are used, `d` blocks are left, and the head goes left.
For every tape `T` beyond the `c` blocks. -/
def Visit (Y : Tape) (c d : Nat) (Y' : Tape) : Prop := ∀ T, Rch (atY (blk c T) Y) (goL (blk d T) Y')

/-- A visit that ends in the other phase: the head is on the 1 in front of the remaining blocks. -/
def Conv (Y : Tape) (c d : Nat) (X : Tape) : Prop := ∀ T, Rch (atY (blk c T) Y) (goL (cons true (blk d T)) X)

/-- The visits from the word `Y` to the next conversion, at the word `X`.  `K` blocks are needed; `g` blocks are added in
all, `l` are used. -/
inductive Climb : Tape → Tape → Nat → Nat → Nat → Prop where
  | conv {Y X : Tape} {c d : Nat} : Conv Y c d X → Climb Y X (max c (3 + c - d)) d c
  | visit {Y Y' X : Tape} {c d K g l : Nat} : Visit Y c d Y' → Climb (cons false Y') X K g l →
      Climb Y X (max c (K + c - d)) (g + d) (l + c)

theorem climb_run {Y X : Tape} {K g l : Nat} (h : Climb Y X K g l) :
    ∀ (n : Nat) (t : Bool), K ≤ n →
      ∃ n' t', Rch (Hub n t Y) (Knee n' t' X) ∧ 3 ≤ n' ∧ n' + l = n + g := by
  induction h with
  | @conv Y X c d hc =>
    intro n t hn
    obtain ⟨q, rfl⟩ : ∃ q, n = c + q := ⟨n - c, by omega⟩
    refine ⟨d + q, t, ?_, by omega, by omega⟩
    have := hc (blk q (tl t))
    rwa [blk, ← rep_add, blk, ← rep_add] at this
  | @visit Y Y' X c d K g l hv _ ih =>
    intro n t hn
    obtain ⟨q, rfl⟩ : ∃ q, n = c + q := ⟨n - c, by omega⟩
    have h1 := hv (blk q (tl t))
    rw [blk, ← rep_add, blk, ← rep_add] at h1
    obtain ⟨n', t', h2, h3, h4⟩ := ih (d + q) (!t) (by omega)
    exact ⟨n', t', (h1.trans (sweep (d + q) t Y')).trans h2, h3, by omega⟩

/-- **One stage, for every word `X`.**  `j` = 1 or 2 has the parity of `m + 1`.  If the visits lead from `0 1^j X` to the
conversion at `X'`, then `m` blocks become `(3m + 3 - j) / 2 + g - l` blocks, for every `m` with `(3m + 3 - j) / 2 ≥ K`. -/
theorem stage_run {X X' : Tape} {j K g l : Nat} (hj : j = 1 ∨ j = 2) (h : Climb (cons false (ones j X)) X' K g l)
    {m n : Nat} (t : Bool) (h3 : 3 ≤ m) (hn : 2 * n + j = 3 * m + 3) (hK : K ≤ n) :
    ∃ (m' : Nat) (t' : Bool) (u : Nat), 0 < u ∧ 3 ≤ m' ∧ m' + l = n + g ∧
      steps u (Knee m t X) = some (Knee m' t' X') := by
  obtain ⟨t1, u, hu, h1⟩ := knee_run m t X h3 hj hn
  obtain ⟨m', t', ⟨v, h2⟩, h4, h5⟩ := climb_run h n t1 hK
  exact ⟨m', t', u + v, by omega, h4, h5, steps_seq trans h1 h2⟩

end H65944
