import Rules
import Blank

/-!
# Sweeps to the right, and what a halt needs

Written by hand.  `sweep_A` and `sweep_E`: the head crosses a run of `k` ones that is followed by a single 0, for
every `k` and every tape beyond.  `halt_E`: if two 0s follow instead and at least two 0s lie behind the head, the
machine halts; `halt_sweep` is the same for a whole sweep over a run of three or more ones.  `halt_needs`: nothing
else halts.  Every halt from blank tape comes from E reading a 0 with a 0 on its right and `00` on its left.
-/

namespace H125234

open TM

/-- `0 1^(k+1) 0 1` becomes `1 1 0^k 1 0` in k + 4 steps, the head going from A in front of it to A behind it. -/
theorem sweep_A (k : Nat) (L R : Tape) :
    steps (k + 4) ⟨L, cons false (cons true (rep k [true] (cons false (cons true R)))), .A⟩ =
      some ⟨cons false (cons true (rep k [false] (cons true (cons true L)))), R, .A⟩ := by
  have h0 : steps 2 ⟨L, cons false (cons true (rep k [true] (cons false (cons true R)))), .A⟩ =
      some ⟨cons true (cons true L), rep k [true] (cons false (cons true R)), .E⟩ := rfl
  have h1 := run_E_1 k (cons true (cons true L)) (cons false (cons true R))
  have h2 : ∀ M : Tape, steps 2 ⟨M, cons false (cons true R), .E⟩ = some ⟨cons false (cons true M), R, .A⟩ :=
    fun _ => rfl
  exact steps_congr trans (a := 2 + k + 2) (by omega) (steps_seq trans (steps_seq trans h0 h1) (h2 _))

/-- `1^k 0 1` becomes `0^k 1 0` in k + 2 steps, the head going from E in front of it to A behind it. -/
theorem sweep_E (k : Nat) (L R : Tape) :
    steps (k + 2) ⟨L, rep k [true] (cons false (cons true R)), .E⟩ =
      some ⟨cons false (cons true (rep k [false] L)), R, .A⟩ := by
  have h2 : ∀ M : Tape, steps 2 ⟨M, cons false (cons true R), .E⟩ = some ⟨cons false (cons true M), R, .A⟩ :=
    fun _ => rfl
  exact steps_seq trans (run_E_1 k L (cons false (cons true R))) (h2 _)

/-- E on a 0, with a 0 on its right and `00` on its left, halts (4 steps later F reads a 0). -/
theorem halt_E (L R : Tape) :
    Halts trans ⟨cons false (cons false L), cons false (cons false R), .E⟩ :=
  ⟨4, ⟨L, cons false (cons true (cons true (cons true R))), .F⟩, rfl, rfl⟩

/-- A on the first cell of `0 1^(k+3) 0 0` halts, for every `k` and every tape around it. -/
theorem halt_sweep (k : Nat) (L R : Tape) :
    Halts trans ⟨L, cons false (cons true (rep (k + 2) [true] (cons false (cons false R)))), .A⟩ := by
  have h0 : steps 2 ⟨L, cons false (cons true (rep (k + 2) [true] (cons false (cons false R)))), .A⟩ =
      some ⟨cons true (cons true L), rep (k + 2) [true] (cons false (cons false R)), .E⟩ := rfl
  have h1 := run_E_1 (k + 2) (cons true (cons true L)) (cons false (cons false R))
  obtain ⟨n, c, h2, h3⟩ := halt_E (rep k [false] (cons true (cons true L))) R
  exact ⟨_, c, steps_seq trans (steps_seq trans h0 h1) h2, h3⟩

/-- The only configurations that lead into the halt: E on a 0, a 0 on its right, `00` on its left. -/
def Doomed (c : Config) : Prop :=
  c.st = .E ∧ c.r 0 = false ∧ c.r 1 = false ∧ c.l 0 = false ∧ c.l 1 = false

/-- What is known of the cells next to the head as long as no doomed configuration has occurred. -/
def Fine (c : Config) : Prop :=
  match c.st with
  | .A | .D => True
  | .B => c.l 0 = true
  | .C => c.r 0 = true ∨ (c.l 0 = true ∧ (c.l 1 = true ∨ (c.l 2 = true ∧ c.l 3 = true)))
  | .E => (c.l 0 = true ∧ c.l 1 = true) ∨ (c.l 0 = false ∧ c.l 1 = true ∧ c.l 2 = true) ∨
      (c.l 0 = false ∧ c.l 1 = false)
  | .F => c.r 0 = true ∧ (c.l 0 = true ∨ (c.l 1 = true ∧ c.l 2 = true))

theorem fine_step {c d : Config} (hc : Fine c) (h : step c = some d) : Fine d ∨ Doomed c := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h0 : r 0 <;>
    simp only [step, TM.step, trans, h0, Option.some.injEq, reduceCtorEq] at h <;> try subst h
  all_goals
    simp only [Fine, Doomed, tail, cons, h0] at hc ⊢
    cases h1 : r 1 <;> cases a0 : l 0 <;> cases a1 : l 1 <;> cases a2 : l 2 <;> simp_all

theorem fine_run : ∀ (n : Nat) {c d : Config}, Fine c → steps n c = some d →
    Fine d ∨ ∃ m e, m < n ∧ steps m c = some e ∧ Doomed e := by
  intro n
  induction n with
  | zero => intro c d hc h; simp [steps] at h; subst h; exact .inl hc
  | succ n ih =>
    intro c d hc h
    cases hs : step c with
    | none => simp [steps, TM.steps, step] at h hs; simp [hs] at h
    | some c' =>
      have h' : steps n c' = some d := by rw [← h]; exact (steps_succ_of_step trans n hs).symm
      rcases fine_step hc hs with hf | hd
      · rcases ih hf h' with hf' | ⟨m, e, hm, he, hd⟩
        · exact .inl hf'
        · exact .inr ⟨m + 1, e, by omega, (steps_succ_of_step trans m hs).trans he, hd⟩
      · exact .inr ⟨0, c, by omega, rfl, hd⟩

/-- **The machine halts from blank tape exactly when E, at some step, reads a 0 with a 0 on its right and `00` on
its left.** -/
theorem halts_iff_doomed : HaltsFromBlank ↔ ∃ n c, steps n init = some c ∧ Doomed c := by
  constructor
  · rintro ⟨n, c, h, hn⟩
    rcases fine_run n (c := init) trivial h with hf | ⟨m, e, _, he, hd⟩
    · obtain ⟨hs, hr⟩ := (step_none_iff c).1 hn
      obtain ⟨l, r, s⟩ := c
      simp at hs hr; subst hs
      simp [Fine, hr] at hf
    · exact ⟨m, e, he, hd⟩
  · rintro ⟨n, ⟨l, r, s⟩, h, hs, r0, r1, l0, l1⟩
    simp at hs r0 r1 l0 l1; subst hs
    have hl : l = cons false (cons false (tail (tail l))) := by
      funext i; exact match i with | 0 => l0 | 1 => l1 | _ + 2 => rfl
    have hr : r = cons false (cons false (tail (tail r))) := by
      funext i; exact match i with | 0 => r0 | 1 => r1 | _ + 2 => rfl
    rw [hl, hr] at h
    obtain ⟨k, d, h1, h2⟩ := halt_E (tail (tail l)) (tail (tail r))
    exact ⟨n + k, d, steps_seq trans h h1, h2⟩

end H125234
