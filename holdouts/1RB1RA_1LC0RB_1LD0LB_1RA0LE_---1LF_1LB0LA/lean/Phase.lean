import Machine
import Sweep
import TM.RLE
import TM.RSim

/-!
# A phase depends on the zero block only through z mod 4

The run of 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA is a sequence of phases.  A phase starts at `pc P z`: the
stack `P` (a finite word, then blank tape), a block `0^z` (z odd), and the head on the blank cell right of it in
state B.  This file proves, for every z of one residue at once:

* `entry3`, `entry1`: z = 4k + 11 or 4k + 13.  156 steps lay down `1^20`; then k sweeps (`sweeps`, from the sweep rule
  of `Sweep.lean`) each eat four 0s and add six 1s; then the head runs back left over the 1s in state F and reaches the
  stack with one or three 0s left.  Then the tape right of the head is the word `W r3` and a block `1^(6k+19)`.
* The phase end (`drive`, `drive_ok`) is a walk in the stack that may cross that block any number of times: a walk
  on the finite piece of tape left of the block (`k1`, a bounded run checked cell by cell), then either state B turns
  the whole block into 0s (the next phase starts), or state A crosses it, the head comes back in state F as in a sweep
  (`k2`, proved for every k), and the next walk starts.  This is how the stack's own zero blocks are eaten ("the same
  game one level down"), and the 1s each such sweep adds are the bonus c.  No move depends on k.
* `phase_sym`: so one evaluation of `drive` on the stack, which does not involve k, decides the phase for **every**
  k: the next stack and z' = 6k + c', with c' and the step count (quadratic in k) given exactly.  This is the
  reduction `py/drive.py` used with a stand-in zero block, now proved.
* `phase` and `phase_ok`: the same as a function of the exact z; `runP`, `runP_ok`, `init_ok`: phases chained from
  blank tape (the first starts at step 218 with the stack `1^14` and z = 11).  `Orbit.lean` evaluates them.

A phase that `drive` cannot decide (a walk that halts, leaves its piece on the left, or comes onto the block in a
state other than A or B, or a block too short for the F pass) makes `phase` fail; it never yields a false claim.
Written by hand; `findR` (from `TM/RLE.lean`) only guesses walk lengths, which `bsteps` then checks.
-/

namespace H55074
open TM

/-! ## Rewriting runs -/

theorem rep2 (x : Bool) (n : Nat) (s : Tape) : rep n [x, x] s = rep (2 * n) [x] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; rfl

theorem cons_one (x : Bool) (s : Tape) : cons x s = rep 1 [x] s := rfl

theorem rep_rep (x : Bool) (a b : Nat) (s : Tape) : rep a [x] (rep b [x] s) = rep (a + b) [x] s :=
  (rep_add a b [x] s).symm

theorem rep_congr {a b : Nat} (h : a = b) (w : List Bool) (s : Tape) : rep a w s = rep b w s := by rw [h]

/-- The tape the sweep rule leaves is `1^(2b+12)`, i.e. `(11)^(b+6)`. -/
theorem sweep_out (b : Nat) (X : Tape) :
    cons true (cons true (cons true (rep (b + 1) [true, true] (cons true (cons true (cons true (cons true
      (cons true (cons true (cons true X)))))))))) = rep (b + 6) [true, true] X := by
  simp only [rep2, cons_one true, rep_rep]
  exact rep_congr (by omega) _ _

/-! ## The pieces of a phase -/

set_option maxRecDepth 100000 in
/-- The first 156 steps of a phase: the head, on the blank cell right of the zero block, lays down `1^20`. -/
theorem start (L : Tape) :
    steps 156 ⟨rep 10 [false] L, blank, .B⟩ = some ⟨rep 10 [true, true] L, blank, .A⟩ := rfl

/-- `C b j`: the steps of `j` sweeps starting with `(11)^(b+3)`. -/
def C (b j : Nat) : Nat := j * (10 * b + 23) + 15 * (j * j)

theorem C_succ (b j : Nat) : C b (j + 1) = (10 * b + 38) + C (b + 3) j := by
  unfold C; grind

/-- `j` sweeps: four 0s eaten and six 1s gained per sweep. -/
theorem sweeps (a j : Nat) (L : Tape) : ∀ b : Nat,
    steps (C b j) ⟨rep (b + 3) [true, true] (rep (a + 2 * j) [false, false] L), blank, .A⟩ =
      some ⟨rep (b + 3 + 3 * j) [true, true] (rep a [false, false] L), blank, .A⟩ := by
  induction j with
  | zero => intro b; simp [C]
  | succ j ih =>
    intro b
    have h1 := sweep (a + 2 * j) b L
    rw [show a + 2 * j + 2 = a + 2 * (j + 1) by omega, sweep_out] at h1
    have h2 := ih (b + 3)
    rw [C_succ]
    rw [show b + 3 + 3 * (j + 1) = b + 3 + 3 + 3 * j by omega]
    exact steps_seq trans h1 h2

theorem lead (b : Nat) (Y : Tape) :
    steps 8 ⟨rep (b + 3) [true, true] Y, blank, .A⟩ =
      some ⟨rep (b + 1) [true, true] Y, app [true, true, false] (rep 1 [true, true] (cons true blank)), .F⟩ := rfl

theorem fcross (b : Nat) (Y R : Tape) :
    steps ((b + 1) * 8) ⟨rep (b + 1) [true, true] Y, app [true, true, false] R, .F⟩ =
      some ⟨Y, app [true, true, false] (rep (b + 1) [true, true] R), .F⟩ :=
  cross_l trans (u := [true, true, false]) (w := [true, true]) (v := [true, true])
    (fun _ _ => rfl) (b + 1) Y R

theorem tail_ones (b : Nat) : rep (b + 1) [true, true] (rep 1 [true, true] (cons true blank)) =
    rep (2 * b + 5) [true] blank := by
  simp only [rep2, cons_one true, rep_rep]
  exact rep_congr (by omega) _ _

/-- The end of the sweeps when one 0 is left (z ≡ 3 mod 4): the head reaches the stack in state B. -/
theorem end3 (b : Nat) (a : Bool) (L : Tape) :
    steps (8 * b + 20) ⟨rep (b + 3) [true, true] (cons false (cons a L)), blank, .A⟩ =
      some ⟨L, cons a (app [false, true, true, false] (rep (2 * b + 5) [true] blank)), .B⟩ := by
  have h2 : ∀ R : Tape, steps 4 ⟨cons false (cons a L), app [true, true, false] R, .F⟩ =
      some ⟨L, cons a (app [false, true, true, false] R), .B⟩ := fun _ => rfl
  have := steps_seq trans (lead b _) (steps_seq trans (fcross b _ _) (h2 _))
  rw [tail_ones] at this
  exact steps_congr trans (by omega) this

/-- The end of the sweeps when three 0s are left (z ≡ 1 mod 4): the head reaches the stack in state D. -/
theorem end1 (b : Nat) (a : Bool) (L : Tape) :
    steps (8 * b + 22) ⟨rep (b + 3) [true, true] (cons false (cons false (cons false (cons a L)))), blank, .A⟩ =
      some ⟨L, cons a (app [true, true, false, true, true, false] (rep (2 * b + 5) [true] blank)), .D⟩ := by
  have h2 : ∀ R : Tape, steps 6 ⟨cons false (cons false (cons false (cons a L))), app [true, true, false] R, .F⟩ =
      some ⟨L, cons a (app [true, true, false, true, true, false] R), .D⟩ := fun _ => rfl
  have := steps_seq trans (lead b _) (steps_seq trans (fcross b _ _) (h2 _))
  rw [tail_ones] at this
  exact steps_congr trans (by omega) this

/-- From a phase start with `z = 4k + 11` to the moment the head first reaches the stack. -/
theorem entry3 (k : Nat) (a : Bool) (L : Tape) :
    steps (156 + C 7 k + (8 * (7 + 3 * k) + 20)) ⟨rep (4 * k + 11) [false] (cons a L), blank, .B⟩ =
      some ⟨L, cons a (app [false, true, true, false] (rep (6 * k + 19) [true] blank)), .B⟩ := by
  have e : rep (4 * k + 11) [false] (cons a L) =
      rep 10 [false] (rep (0 + 2 * k) [false, false] (cons false (cons a L))) := by
    simp only [rep2, cons_one false, rep_rep]; exact rep_congr (by omega) _ _
  rw [e]
  have h := steps_seq trans (start _) (steps_seq trans (sweeps 0 k _ 7) (by rw [show 7 + 3 + 3 * k = 7 + 3 * k + 3 by omega]; exact end3 (7 + 3 * k) a L))
  rw [show 2 * (7 + 3 * k) + 5 = 6 * k + 19 by omega] at h
  exact steps_congr trans (by omega) h

/-- From a phase start with `z = 4k + 13` to the moment the head first reaches the stack. -/
theorem entry1 (k : Nat) (a : Bool) (L : Tape) :
    steps (156 + C 7 k + (8 * (7 + 3 * k) + 22)) ⟨rep (4 * k + 13) [false] (cons a L), blank, .B⟩ =
      some ⟨L, cons a (app [true, true, false, true, true, false] (rep (6 * k + 19) [true] blank)), .D⟩ := by
  have e : rep (4 * k + 13) [false] (cons a L) =
      rep 10 [false] (rep (1 + 2 * k) [false, false] (cons false (cons a L))) := by
    simp only [rep2, cons_one false, rep_rep]; exact rep_congr (by omega) _ _
  rw [e]
  have h := steps_seq trans (start _) (steps_seq trans (sweeps 1 k _ 7) (by rw [show 7 + 3 + 3 * k = 7 + 3 * k + 3 by omega]; exact end1 (7 + 3 * k) a L))
  rw [show 2 * (7 + 3 * k) + 5 = 6 * k + 19 by omega] at h
  exact steps_congr trans (by omega) h

/-- State B turns a block of 1s into 0s, moving right. -/
theorem bcross (m : Nat) (X : Tape) :
    steps m ⟨X, rep m [true] blank, .B⟩ = some ⟨rep m [false] X, blank, .B⟩ := by
  have := cross_r trans (s := 1) (u := []) (w := [true]) (v := [false]) (q := .B) (fun _ _ => rfl) m X blank
  simpa using this


/-! ## The moves of a phase end, for every k -/

/-- A phase start: the stack `P` (nearest cell first, blank tape beyond), the zero block `0^z`, and the head on the
blank cell right of it in state B. -/
def pc (P : List Bool) (z : Nat) : Config := ⟨rep z [false] (app P blank), blank, .B⟩

/-- A configuration of a phase end with the block of 1s left by the outer sweeps, `1^(6k+c)`, as the last thing on
the tape: `k1` the head left of it (the finite word `u` between head and block), `k2` the head in state A on the
blank cell right of it. -/
inductive Pos where
  | k1 (l u : List Bool) (q : St) (c : Nat)
  | k2 (l : List Bool) (c : Nat)

def Pos.den (k : Nat) : Pos → Config
  | .k1 l u q c => ⟨app l blank, app u (rep (6 * k + c) [true] blank), q⟩
  | .k2 l c => ⟨rep (6 * k + c) [true] (app l blank), blank, .A⟩

/-- The end of a phase: state B has turned the block of 1s into the next zero block. -/
def endC (k : Nat) (l : List Bool) (c : Nat) : Config := ⟨rep (6 * k + c) [false] (app l blank), blank, .B⟩

/-- Leading 0s of a stack (they join the next zero block). -/
def lead0 : List Bool → Nat × List Bool
  | false :: l => match lead0 l with | (t, r) => (t + 1, r)
  | l => (0, l)

theorem app_lead0 : ∀ (l : List Bool) (s : Tape), app l s = rep (lead0 l).1 [false] (app (lead0 l).2 s)
  | [], _ => rfl
  | true :: _, _ => rfl
  | false :: l, s => by
    simp only [lead0, app_cons]
    rw [app_lead0 l s]
    rfl

/-- Blank cells at the far end of a stack are dropped. -/
def trimR : List Bool → List Bool
  | [] => []
  | x :: l =>
    match x, trimR l with
    | false, [] => []
    | x, t => x :: t

theorem app_trimR : ∀ l : List Bool, app (trimR l) blank = app l blank
  | [] => rfl
  | x :: l => by
    have ih := app_trimR l
    cases x <;> cases h : trimR l <;> simp only [trimR, h, app_cons] <;> rw [← ih, h]
    · exact cons_false_blank.symm
    all_goals rfl

/-- Blank cells a walk may use beyond the stack. -/
def PAD : Nat := 64
/-- Steps the search for the end of a walk may try. -/
def FUEL : Nat := 100000000

/-- A walk on the finite piece left of the block: the stack (with `PAD` blank cells beyond it) and the word `u`.  It
ends when the head steps onto the block.  Finding `n` is an unchecked search; the result is the bounded run. -/
def k1run (l u : List Bool) (q : St) : Option (Nat × List Bool × St) :=
  match findR trans FUEL 0 (l ++ List.replicate PAD false, u, q) with
  | none => none
  | some n =>
    match bsteps trans n (l ++ List.replicate PAD false, u, q) with
    | some (l', [], s) => some (n, l', s)
    | _ => none

theorem k1run_spec {l u : List Bool} {q : St} {n : Nat} {l' : List Bool} {s : St}
    (h : k1run l u q = some (n, l', s)) :
    bsteps trans n (l ++ List.replicate PAD false, u, q) = some (l', [], s) := by
  unfold k1run at h
  split at h
  · cases h
  · split at h
    · rename_i e
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact e
    · cases h

/-- State A crosses a block of 1s, moving right. -/
theorem across (m : Nat) (X : Tape) :
    steps m ⟨X, rep m [true] blank, .A⟩ = some ⟨rep m [true] X, blank, .A⟩ := by
  have := cross_r trans (s := 1) (u := []) (w := [true]) (v := [true]) (q := .A) (fun _ _ => rfl) m X blank
  simpa using this

theorem k1_ok {l u : List Bool} {q s : St} {n : Nat} {l' : List Bool} (h : k1run l u q = some (n, l', s)) (m : Nat) :
    steps n ⟨app l blank, app u (rep m [true] blank), q⟩ = some ⟨app (trimR l') blank, rep m [true] blank, s⟩ := by
  have h1 := bsteps_spec trans n (k1run_spec h) blank (rep m [true] blank)
  rw [RS.app_append_false_blank] at h1
  rw [app_trimR]
  exact h1

/-- Leading 1s of a stack (they join the block of 1s). -/
def lead1 : List Bool → Nat × List Bool
  | true :: l => match lead1 l with | (t, r) => (t + 1, r)
  | l => (0, l)

theorem app_lead1 : ∀ (l : List Bool) (s : Tape), app l s = rep (lead1 l).1 [true] (app (lead1 l).2 s)
  | [], _ => rfl
  | false :: _, _ => rfl
  | true :: l, s => by
    simp only [lead1, app_cons]
    rw [app_lead1 l s]
    rfl

theorem app_replicate (n : Nat) (x : Bool) (s : Tape) : app (List.replicate n x) s = rep n [x] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih]; rfl

/-- From state A right of the block, the head goes back over it in state F (as in a sweep) and arrives at the
stack, `1^(6k+2h+e)` with `h ≥ 3`. -/
theorem k2_ok (k h e : Nat) (hh : 3 ≤ h) (l : List Bool) :
    steps (24 * k + (8 + 8 * (h - 2))) ⟨rep (6 * k + (2 * h + e)) [true] (app l blank), blank, .A⟩ =
      some ⟨app (List.replicate e true ++ l) blank, app [true, true, false] (rep (6 * k + (2 * h - 1)) [true] blank), .F⟩ := by
  have e1 : rep (6 * k + (2 * h + e)) [true] (app l blank) =
      rep ((3 * k + h - 3) + 3) [true, true] (rep e [true] (app l blank)) := by
    rw [rep2, rep_rep]; exact rep_congr (by omega) _ _
  have hs := steps_seq trans (lead (3 * k + h - 3) (rep e [true] (app l blank)))
    (fcross (3 * k + h - 3) (rep e [true] (app l blank)) _)
  rw [tail_ones] at hs
  rw [e1, ← app_app, app_replicate]
  rw [show 6 * k + (2 * h - 1) = 2 * (3 * k + h - 3) + 5 by omega]
  exact steps_congr trans (a := 8 + (3 * k + h - 3 + 1) * 8) (by omega) hs

/-- The phase end, move by move.  Result: the stack `l` and the constant `c` of the next zero block `0^(6k+c)` (before
the 0s at the near end of `l` join it), and the steps `α·k + β`. -/
def drive : Nat → Pos → Option (List Bool × Nat × Nat × Nat)
  | 0, _ => none
  | f + 1, .k1 l u q c =>
    match k1run l u q with
    | some (n, l', .B) => some (trimR l', c, 6, n + c)
    | some (n, l', .A) =>
      match drive f (.k2 (trimR l') c) with
      | some (l2, c2, α, β) => some (l2, c2, α + 6, β + (n + c))
      | none => none
    | _ => none
  | f + 1, .k2 l c =>
    if 6 ≤ c + (lead1 l).1 then
      match drive f (.k1 (List.replicate ((c + (lead1 l).1) % 2) true ++ (lead1 l).2) [true, true, false] .F
          (2 * ((c + (lead1 l).1) / 2) - 1)) with
      | some (l2, c2, α, β) => some (l2, c2, α + 24, β + (8 + 8 * ((c + (lead1 l).1) / 2 - 2)))
      | none => none
    else none

theorem drive_ok : ∀ (f : Nat) (p : Pos) {l : List Bool} {c α β : Nat}, drive f p = some (l, c, α, β) →
    ∀ k, steps (α * k + β) (p.den k) = some (endC k l c)
  | 0, _, _, _, _, _, h => by simp [drive] at h
  | f + 1, .k1 l u q c, l2, c2, α, β, h => by
    intro k
    unfold drive at h
    split at h
    · rename_i n l' hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have h1 := steps_seq trans (k1_ok hr (6 * k + c)) (bcross (6 * k + c) _)
      exact steps_congr trans (by omega) h1
    · rename_i n l' hr
      split at h
      · rename_i l3 c3 α3 β3 hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have h1 := steps_seq trans (k1_ok hr (6 * k + c)) (across (6 * k + c) _)
        have h2 := steps_seq trans h1 (drive_ok f _ hd k)
        exact steps_congr trans (by rw [Nat.add_mul]; omega) h2
      · cases h
    · cases h
  | f + 1, .k2 l c, l2, c2, α, β, h => by
    intro k
    unfold drive at h
    split at h
    · rename_i hc
      split at h
      · rename_i l3 c3 α3 β3 hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have e1 : (Pos.k2 l c).den k = ⟨rep (6 * k + (2 * ((c + (lead1 l).1) / 2) + (c + (lead1 l).1) % 2)) [true]
            (app (lead1 l).2 blank), blank, .A⟩ := by
          simp only [Pos.den]
          rw [app_lead1 l blank, rep_rep,
            show 6 * k + c + (lead1 l).1 = 6 * k + (2 * ((c + (lead1 l).1) / 2) + (c + (lead1 l).1) % 2) by omega]
        rw [e1]
        have h1 := k2_ok k ((c + (lead1 l).1) / 2) ((c + (lead1 l).1) % 2) (by omega) (lead1 l).2
        have h2 := steps_seq trans h1 (drive_ok f _ hd k)
        exact steps_congr trans (by rw [Nat.add_mul]; omega) h2
      · cases h
    · cases h

/-! ## A phase for every z of one residue -/

/-- What the outer sweeps leave right of the stack (`r3`: z ≡ 3 mod 4, else z ≡ 1), and the state of the head. -/
def W (r3 : Bool) : List Bool := if r3 then [false, true, true, false] else [true, true, false, true, true, false]
def Q (r3 : Bool) : St := if r3 then .B else .D

/-- Moves a phase end may take. -/
def DF : Nat := 100000

/-- The steps from a phase start to the first visit of the stack. -/
def entryCost (r3 : Bool) (k : Nat) : Nat := 156 + C 7 k + (8 * (7 + 3 * k) + if r3 then 20 else 22)

theorem entry (r3 : Bool) (k : Nat) (a : Bool) (Pr : List Bool) :
    steps (entryCost r3 k) (pc (a :: Pr) (4 * k + if r3 then 11 else 13)) =
      some ((Pos.k1 Pr (a :: W r3) (Q r3) 19).den k) := by
  cases r3
  · exact entry1 k a (app Pr blank)
  · exact entry3 k a (app Pr blank)

theorem endC_pc (k : Nat) (l : List Bool) (c : Nat) :
    endC k l c = pc (trimR (lead0 l).2) (6 * k + c + (lead0 l).1) := by
  simp only [endC, pc]
  rw [app_lead0 l blank, rep_rep, app_trimR]

/-- **Only z mod 4 and the stack matter.**  For a stack `a :: Pr` and a residue (`r3`: z = 4k + 11, else
z = 4k + 13), one evaluation of `drive`, which does not involve k, gives the next stack `P'`, a constant `c` and step
coefficients; then for **every** k the phase from `0^z` ends at the zero block `0^(6k + c)` (that is, zmap z + c - 19)
with the stack `P'`. -/
theorem phase_sym {r3 : Bool} {a : Bool} {Pr l : List Bool} {c α β : Nat}
    (h : drive DF (.k1 Pr (a :: W r3) (Q r3) 19) = some (l, c, α, β)) (k : Nat) :
    steps (entryCost r3 k + (α * k + β)) (pc (a :: Pr) (4 * k + if r3 then 11 else 13)) =
      some (pc (trimR (lead0 l).2) (6 * k + c + (lead0 l).1)) := by
  rw [← endC_pc]
  exact steps_seq trans (entry r3 k a Pr) (drive_ok DF _ h k)

/-- One phase as a function of the stack and the exact z (a big number). -/
def phase (P : List Bool) (z : Nat) : Option (List Bool × Nat × Nat) :=
  match P with
  | [] => none
  | a :: Pr =>
    let r3 := decide (z % 4 = 3)
    let k := (z - if r3 then 11 else 13) / 4
    if (z % 4 = 3 ∧ 11 ≤ z) ∨ (z % 4 = 1 ∧ 13 ≤ z) then
      match drive DF (.k1 Pr (a :: W r3) (Q r3) 19) with
      | some (l, c, α, β) => some (trimR (lead0 l).2, 6 * k + c + (lead0 l).1, entryCost r3 k + (α * k + β))
      | none => none
    else none

theorem phase_ok {P P' : List Bool} {z z' n : Nat} (h : phase P z = some (P', z', n)) :
    steps n (pc P z) = some (pc P' z') := by
  unfold phase at h
  split at h
  · cases h
  · rename_i a Pr
    split at h
    · rename_i hz
      dsimp only at h
      split at h
      · rename_i l c α β hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := phase_sym hd ((z - if decide (z % 4 = 3) then 11 else 13) / 4)
        have e : 4 * ((z - if decide (z % 4 = 3) then 11 else 13) / 4) + (if decide (z % 4 = 3) then 11 else 13) = z := by
          by_cases h3 : z % 4 = 3 <;> simp [h3] <;> omega
        rw [e] at this
        exact this
      · cases h
    · cases h

/-! ## The run from blank tape, phase by phase -/

/-- `i` phases from the stack `P`, zero block `z`, after `N` steps. -/
def runP : Nat → List Bool × Nat × Nat → Option (List Bool × Nat × Nat)
  | 0, s => some s
  | i + 1, (P, z, N) =>
    match phase P z with
    | none => none
    | some (P', z', n) => runP i (P', z', N + n)

theorem runP_ok : ∀ (i : Nat) {P z N P' z' N'}, steps N init = some (pc P z) →
    runP i (P, z, N) = some (P', z', N') → steps N' init = some (pc P' z')
  | 0, _, _, _, _, _, _, h0, h => by
    simp only [runP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact h0
  | i + 1, P, z, N, _, _, _, h0, h => by
    simp only [runP] at h
    split at h
    · cases h
    · rename_i P2 z2 n hp
      exact runP_ok i (steps_seq trans h0 (phase_ok hp)) h

set_option maxRecDepth 100000 in
/-- The first phase starts at step 218 with the stack `1^14` and `z = 11`. -/
theorem init_ok : steps 218 init = some (pc (List.replicate 14 true) 11) := by
  have hb : bsteps trans 218 (List.replicate 40 false, List.replicate 40 false, .A) =
      some (List.replicate 11 false ++ List.replicate 14 true ++ List.replicate 25 false,
        List.replicate 30 false, .B) := by decide
  have := bsteps_spec trans 218 hb blank blank
  have e0 : ∀ n, app (List.replicate n false) blank = blank := fun n => by
    have := RS.app_append_false_blank [] n; simpa using this
  rw [e0, e0, ← app_app, e0, ← app_app, app_replicate 11] at this
  exact this

end H55074
