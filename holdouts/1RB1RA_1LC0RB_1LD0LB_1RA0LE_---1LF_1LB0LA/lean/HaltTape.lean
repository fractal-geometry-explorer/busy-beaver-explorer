import Phase

/-!
# The stack does not protect the machine: a tape of its own shape that halts

`Phase.lean` leaves one question about 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA: can a phase-end walk in the stack
halt?  It can.  The run from blank tape starts its first phase at `pc 1^14 11`.  `halts_of_start`: from `pc 1^14 Z`,
the same tape with another odd number `Z` (67 digits) in place of 11, the machine halts, in phase 220.  So no property
of the stacks that holds for `1^14` and is kept by phases of both residues can show that the machine never halts.
Nothing here is about the run from blank tape, which stays open.

`driveH` is `drive` with a halting walk as its good end; `driveH_ok` holds for every size of the block of 1s.
`Z` and the walk lengths are found by unchecked searches (`py/halting_start.py`, `haltN`); the kernel checks the run.
-/

namespace H55074
open TM

/-- Steps until the head stands on a 0 in state E (an unchecked search; `none` if that does not happen). -/
def haltN : Nat → Nat → List Bool × List Bool × St → Option Nat
  | 0, _, _ => none
  | _ + 1, n, (_, false :: _, .E) => some n
  | f + 1, n, c =>
    match bsteps trans 1 c with
    | none => none
    | some c' => haltN f (n + 1) c'

/-- A walk left of the block of 1s that ends in the halting configuration. -/
def k1halt (l u : List Bool) (q : St) : Bool :=
  match haltN FUEL 0 (l ++ List.replicate PAD false, u, q) with
  | none => false
  | some n =>
    match bsteps trans n (l ++ List.replicate PAD false, u, q) with
    | some (_, false :: _, .E) => true
    | _ => false

theorem k1halt_ok {l u : List Bool} {q : St} (h : k1halt l u q = true) (X : Tape) :
    Halts trans ⟨app l blank, app u X, q⟩ := by
  unfold k1halt at h
  split at h
  · cases h
  · rename_i n _
    split at h
    · rename_i l' r' e
      have h1 := bsteps_spec trans n e blank X
      rw [RS.app_append_false_blank] at h1
      exact ⟨n, _, h1, rfl⟩
    · cases h

theorem halts_after {n : Nat} {c c' : Config} (h : steps n c = some c') (hh : Halts trans c') : Halts trans c := by
  obtain ⟨m, d, hm, hd⟩ := hh
  exact ⟨n + m, d, steps_seq trans h hm, hd⟩

/-- The phase end, move by move, until a walk halts. -/
def driveH : Nat → Pos → Bool
  | 0, _ => false
  | f + 1, .k1 l u q c =>
    match k1run l u q with
    | some (_, l', .A) => driveH f (.k2 (trimR l') c)
    | some _ => false
    | none => k1halt l u q
  | f + 1, .k2 l c =>
    if 6 ≤ c + (lead1 l).1 then
      driveH f (.k1 (List.replicate ((c + (lead1 l).1) % 2) true ++ (lead1 l).2) [true, true, false] .F
        (2 * ((c + (lead1 l).1) / 2) - 1))
    else false

theorem driveH_ok : ∀ (f : Nat) (p : Pos), driveH f p = true → ∀ k, Halts trans (p.den k)
  | 0, _, h => by simp [driveH] at h
  | f + 1, .k1 l u q c, h => by
    intro k
    unfold driveH at h
    split at h
    · rename_i n l' hr
      exact halts_after (steps_seq trans (k1_ok hr (6 * k + c)) (across (6 * k + c) _)) (driveH_ok f _ h k)
    · cases h
    · exact k1halt_ok h _
  | f + 1, .k2 l c, h => by
    intro k
    unfold driveH at h
    split at h
    · rename_i hc
      have e1 : (Pos.k2 l c).den k = ⟨rep (6 * k + (2 * ((c + (lead1 l).1) / 2) + (c + (lead1 l).1) % 2)) [true]
          (app (lead1 l).2 blank), blank, .A⟩ := by
        simp only [Pos.den]
        rw [app_lead1 l blank, rep_rep,
          show 6 * k + c + (lead1 l).1 = 6 * k + (2 * ((c + (lead1 l).1) / 2) + (c + (lead1 l).1) % 2) by omega]
      rw [e1]
      exact halts_after (k2_ok k ((c + (lead1 l).1) / 2) ((c + (lead1 l).1) % 2) (by omega) (lead1 l).2)
        (driveH_ok f _ h k)
    · cases h

/-- One phase from the stack `P` and zero block `z` halts. -/
def phaseH (P : List Bool) (z : Nat) : Bool :=
  match P with
  | [] => false
  | a :: Pr =>
    let r3 := decide (z % 4 = 3)
    decide ((z % 4 = 3 ∧ 11 ≤ z) ∨ (z % 4 = 1 ∧ 13 ≤ z)) && driveH DF (.k1 Pr (a :: W r3) (Q r3) 19)

theorem phaseH_ok {P : List Bool} {z : Nat} (h : phaseH P z = true) : Halts trans (pc P z) := by
  unfold phaseH at h
  split at h
  · cases h
  · rename_i a Pr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hz, hd⟩ := h
    have e : 4 * ((z - if decide (z % 4 = 3) then 11 else 13) / 4) + (if decide (z % 4 = 3) then 11 else 13) = z := by
      by_cases h3 : z % 4 = 3 <;> simp [h3] <;> omega
    have := halts_after (entry (decide (z % 4 = 3)) ((z - if decide (z % 4 = 3) then 11 else 13) / 4) a Pr)
      (driveH_ok DF _ hd _)
    rwa [e] at this

/-- `i` phases, then one that halts. -/
def runH : Nat → List Bool → Nat → Bool
  | 0, P, z => phaseH P z
  | i + 1, P, z =>
    match phase P z with
    | none => false
    | some (P', z', _) => runH i P' z'

theorem runH_ok : ∀ (i : Nat) {P : List Bool} {z : Nat}, runH i P z = true → Halts trans (pc P z)
  | 0, _, _, h => phaseH_ok h
  | i + 1, P, z, h => by
    unfold runH at h
    split at h
    · cases h
    · rename_i hp
      exact halts_after (phase_ok hp) (runH_ok i h)

/-- The zero block found by `py/halting_start.py`. -/
def Z : Nat := 2467935147916755435337625334137099029907334282785653761892540909653

/-- **A halting tape of the machine's own shape.**  `init_ok` starts the phases of the real run at
`pc (List.replicate 14 true) 11`; with `Z` in place of 11 the machine halts in phase 220.  Kernel. -/
theorem halts_of_start : Halts trans (pc (List.replicate 14 true) Z) := runH_ok 219 (by decide +kernel)

end H55074
