import Machine

/-!
# The D1 pair: 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE and 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE

The two tables differ only in D1: this machine (`trans`, bbchallenge 24506) has D1 = `1LD`, its twin
(`trans1`, bbchallenge 55079) has D1 = `0LB`.  D1 is read often in both runs (about 2·10⁶ times per 10⁸ steps), so
they are not step-for-step twins.  But when D reads a 1 with a 0 to its left, both reach the same configuration:

    twin:  0 D>1  →  B>0 0  →  0 C>0  →  D>0 1     (3 steps: D1 0LB, B0 0RC, C0 1LD)
    here:  0 D>1  →  D>0 1                         (1 step: D1 1LD)

So as long as the configuration `1 D>1` (D on a 1 with a 1 to its left; `Bad`) never occurs, this machine's run is
the twin's run with two steps cut out at every D1 (`reach`), and the twin's run is this one with two steps put in
(`reach1`).  Then neither run ever meets `1 D>1` if one of them does not (`noBad_iff`), and the two machines halt
from blank tape together (`halts_iff`).  Hand-written; kernel only.

In simulations neither run meets `1 D>1` in its first 2·10⁹ steps; every D1 read there has a 0 on its left.  A
proof that the twin never halts that also rules out `1 D>1` (the halting route of the twin already contains
`1 1 D>1`) therefore decides this machine too, and the other way round.
-/

namespace H24506.D1Tie

open TM

/-- The twin's table, 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE (the states named as here; it is `H55079.trans`). -/
def trans1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => none
  | .B, false => some (false, .R, .C)
  | .B, true => some (false, .L, .A)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .B)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .B)
  | .E, false => some (true, .L, .F)
  | .E, true => some (false, .L, .C)
  | .F, false => some (true, .L, .B)
  | .F, true => some (true, .R, .E)

/-- The only difference between the two tables is D1. -/
theorem tables_differ_only_in_D1 (q : St) (b : Bool) (h : ¬(q = .D ∧ b = true)) : trans1 q b = trans q b := by
  cases q <;> cases b <;> simp_all [trans1, trans]

/-- `1 D>1`: D reads a 1 and the cell to its left is a 1. -/
def Bad (c : Cfg St) : Prop := c.st = .D ∧ c.r 0 = true ∧ c.l 0 = true

section general

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

theorem steps_succ_last : ∀ (n : Nat) (c : Cfg Q), TM.steps δ (n + 1) c = (TM.steps δ n c).bind (TM.step δ)
  | 0, c => by
      simp only [TM.steps, Option.bind]
      cases TM.step δ c <;> rfl
  | n + 1, c => by
      cases h : TM.step δ c with
      | none => simp [TM.steps, h]
      | some d => rw [steps_succ_of_step δ (n + 1) h, steps_succ_of_step δ n h, steps_succ_last n d]

theorem steps_one_of {c d : Cfg Q} (h : TM.step δ c = some d) : TM.steps δ 1 c = some d := by
  rw [steps_succ_of_step δ 0 h]; rfl

end general

theorem step_same {c : Cfg St} (h : ¬(c.st = .D ∧ c.r 0 = true)) : TM.step trans1 c = TM.step trans c := by
  unfold TM.step; rw [tables_differ_only_in_D1 _ _ h]

/-- The one step here from `0 D>1`. -/
theorem step_D1 {c : Cfg St} (hs : c.st = .D) (hr : c.r 0 = true) :
    TM.step trans c = some ⟨tail c.l, cons (c.l 0) (cons true (tail c.r)), .D⟩ := by
  obtain ⟨l, r, q⟩ := c
  simp only at hs hr; subst hs
  simp [TM.step, hr, trans]

/-- The twin's three steps from `0 D>1` end where this machine's one step does. -/
theorem steps1_D1 {c : Cfg St} (hs : c.st = .D) (hr : c.r 0 = true) (hl : c.l 0 = false) :
    TM.steps trans1 3 c = TM.step trans c := by
  obtain ⟨l, r, q⟩ := c
  simp only at hs hr hl; subst hs
  rw [step_D1 (c := ⟨l, r, .D⟩) rfl hr]
  have h1 : TM.step trans1 ⟨l, r, .D⟩ = some ⟨tail l, cons (l 0) (cons false (tail r)), .B⟩ := by
    simp [TM.step, hr, trans1]
  have h2 : TM.step trans1 ⟨tail l, cons (l 0) (cons false (tail r)), .B⟩ =
      some ⟨cons false (tail l), cons false (tail r), .C⟩ := by
    simp [TM.step, hl, trans1]
  have h3 : TM.step trans1 ⟨cons false (tail l), cons false (tail r), .C⟩ =
      some ⟨tail l, cons false (cons true (tail r)), .D⟩ := by
    simp [TM.step, trans1]
  rw [steps_succ_of_step trans1 2 h1, steps_succ_of_step trans1 1 h2, steps_one_of trans1 h3]
  simp [hl]

/-- The twin's run never meets `1 D>1`. -/
def NoBad1 : Prop := ∀ n c, TM.steps trans1 n init = some c → ¬Bad c
/-- This machine's run never meets `1 D>1`. -/
def NoBad : Prop := ∀ n c, TM.steps trans n init = some c → ¬Bad c

/-- If the twin never meets `1 D>1`, every configuration of this machine's run is one of the twin's run. -/
theorem reach (hb : NoBad1) : ∀ n c, TM.steps trans n init = some c → ∃ m, TM.steps trans1 m init = some c := by
  intro n
  induction n with
  | zero => intro c h; exact ⟨0, h⟩
  | succ n ih =>
    intro c' h
    rw [steps_succ_last] at h
    cases hc : TM.steps trans n init with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      simp only [Option.bind] at h
      obtain ⟨m, hm⟩ := ih c hc
      by_cases hd : c.st = .D ∧ c.r 0 = true
      · have hl : c.l 0 = false := by
          cases e : c.l 0
          · rfl
          · exact absurd ⟨hd.1, hd.2, e⟩ (hb m c hm)
        exact ⟨m + 3, steps_seq trans1 hm (by rw [steps1_D1 hd.1 hd.2 hl]; exact h)⟩
      · exact ⟨m + 1, steps_seq trans1 hm (by rw [steps_one_of trans1 (c := c) (d := c')]; rw [step_same hd]; exact h)⟩

/-- Where the twin is, in terms of this machine's run: at one of its configurations `d`, or one or two steps after a
`0 D>1` configuration `d` of it. -/
def Near (c : Cfg St) : Prop :=
  ∃ m d, TM.steps trans m init = some d ∧
    (c = d ∨ (d.st = .D ∧ d.r 0 = true ∧ d.l 0 = false ∧ ∃ k, (k = 1 ∨ k = 2) ∧ TM.steps trans1 k d = some c))

/-- If this machine never meets `1 D>1`, every configuration of the twin's run is `Near` one of its run. -/
theorem reach1 (hb : NoBad) : ∀ n c, TM.steps trans1 n init = some c → Near c := by
  intro n
  induction n with
  | zero => intro c h; exact ⟨0, c, h, Or.inl rfl⟩
  | succ n ih =>
    intro c' h
    rw [steps_succ_last] at h
    cases hc : TM.steps trans1 n init with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      simp only [Option.bind] at h
      obtain ⟨m, d, hm, hcd⟩ := ih c hc
      rcases hcd with rfl | ⟨hs, hr, hl, k, hk, hkc⟩
      · by_cases hd : c.st = .D ∧ c.r 0 = true
        · have hl : c.l 0 = false := by
            cases e : c.l 0
            · rfl
            · exact absurd ⟨hd.1, hd.2, e⟩ (hb m c hm)
          exact ⟨m, c, hm, Or.inr ⟨hd.1, hd.2, hl, 1, Or.inl rfl, steps_one_of trans1 h⟩⟩
        · rw [step_same hd] at h
          exact ⟨m + 1, c', steps_seq trans hm (steps_one_of trans h), Or.inl rfl⟩
      · have hk1 : TM.steps trans1 (k + 1) d = some c' := by
          rw [steps_succ_last, hkc]; exact h
        rcases hk with rfl | rfl
        · exact ⟨m, d, hm, Or.inr ⟨hs, hr, hl, 2, Or.inr rfl, hk1⟩⟩
        · rw [steps1_D1 hs hr hl] at hk1
          exact ⟨m + 1, c', steps_seq trans hm (steps_one_of trans hk1), Or.inl rfl⟩

theorem noBad_of_noBad1 (hb : NoBad1) : NoBad := by
  intro n c h
  obtain ⟨m, hm⟩ := reach hb n c h
  exact hb m c hm

/-- One or two steps after `0 D>1` the twin is in B or C, so not in D. -/
theorem mid_state {d c : Cfg St} (hs : d.st = .D) (hr : d.r 0 = true) (hl : d.l 0 = false) {k : Nat}
    (hk : k = 1 ∨ k = 2) (h : TM.steps trans1 k d = some c) : (c.st = .B ∨ c.st = .C) ∧ c.r 0 = false := by
  obtain ⟨l, r, q⟩ := d
  simp only at hs hr hl; subst hs
  have h1 : TM.step trans1 ⟨l, r, .D⟩ = some ⟨tail l, cons (l 0) (cons false (tail r)), .B⟩ := by
    simp [TM.step, hr, trans1]
  have h2 : TM.step trans1 ⟨tail l, cons (l 0) (cons false (tail r)), .B⟩ =
      some ⟨cons false (tail l), cons false (tail r), .C⟩ := by
    simp [TM.step, hl, trans1]
  rcases hk with rfl | rfl
  · rw [steps_one_of trans1 h1] at h; cases h; exact ⟨Or.inl rfl, hl⟩
  · rw [steps_succ_of_step trans1 1 h1, steps_one_of trans1 h2] at h; cases h; exact ⟨Or.inr rfl, rfl⟩

theorem noBad1_of_noBad (hb : NoBad) : NoBad1 := by
  intro n c h hbad
  obtain ⟨m, d, hm, hcd⟩ := reach1 hb n c h
  rcases hcd with rfl | ⟨hs, hr, hl, k, hk, hkc⟩
  · exact hb m c hm hbad
  · obtain ⟨hst, _⟩ := mid_state hs hr hl hk hkc
    rcases hst with e | e <;> rw [hbad.1] at e <;> cases e

/-- Either run avoids `1 D>1` exactly when the other one does. -/
theorem noBad_iff : NoBad ↔ NoBad1 := ⟨noBad1_of_noBad, noBad_of_noBad1⟩

/-- **The tie.** If either run avoids `1 D>1`, the two machines halt from blank tape together. -/
theorem halts_iff (hb : NoBad ∨ NoBad1) : HaltsFromBlank ↔ TM.Halts trans1 init := by
  have hb1 : NoBad1 := hb.elim noBad1_of_noBad id
  have hb2 : NoBad := noBad_of_noBad1 hb1
  constructor
  · rintro ⟨n, c, hc, hh⟩
    obtain ⟨m, hm⟩ := reach hb1 n c hc
    refine ⟨m, c, hm, ?_⟩
    have hd : ¬(c.st = .D ∧ c.r 0 = true) := by
      rintro ⟨hs, hr⟩; rw [step_D1 hs hr] at hh; cases hh
    rw [step_same hd]; exact hh
  · rintro ⟨n, c, hc, hh⟩
    obtain ⟨m, d, hm, hcd⟩ := reach1 hb2 n c hc
    rcases hcd with rfl | ⟨hs, hr, hl, k, hk, hkc⟩
    · refine ⟨m, c, hm, ?_⟩
      have hd : ¬(c.st = .D ∧ c.r 0 = true) := by
        rintro ⟨hs, hr⟩
        have : TM.step trans1 c = some ⟨tail c.l, cons (c.l 0) (cons false (tail c.r)), .B⟩ := by
          obtain ⟨l, r, q⟩ := c; simp only at hs hr; subst hs; simp [TM.step, hr, trans1]
        rw [this] at hh; cases hh
      rw [← step_same hd]; exact hh
    · obtain ⟨hst, hr0⟩ := mid_state hs hr hl hk hkc
      exfalso
      obtain ⟨l, r, q⟩ := c
      simp only at hst hr0
      rcases hst with rfl | rfl <;> simp [TM.step, hr0, trans1] at hh

/-- So a proof that the twin never halts and never meets `1 D>1` is a proof that this machine never halts. -/
theorem never_halts_of_twin (hb : NoBad1) (hn : ¬TM.Halts trans1 init) : ¬HaltsFromBlank :=
  fun h => hn ((halts_iff (Or.inr hb)).mp h)

end H24506.D1Tie
