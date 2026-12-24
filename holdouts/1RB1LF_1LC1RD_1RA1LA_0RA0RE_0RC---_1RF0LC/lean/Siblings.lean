import Model
import TM.Insert

/-!
# The two same-table siblings of 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC

`1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` (bbchallenge id 22465; mirrored, renamed) and
`1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` (id 126070; renamed) are this machine's table started in state B and
in state C. Both runs reach a step start `1 A> 0 b^N 1` (wall `1`, b = 110) after a short opening run, so both
halting questions are questions about the same step map and the same integer model as this machine's, from
another seed:

| machine | start here | opening run | step start |
|---|---|---|---|
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | B | 11,136 steps | wall `1`, N = 51 (model `[]`, 51) |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | C | 10,980 steps | wall `1`, N = 52 (model `[]`, 52) |

Everything below reuses `stepMap`, `step_next`, `step_halt` (Reduction.lean) and `mstepN`, `stepRes_complete`,
`step_ok1` (Model.lean) unchanged; only the seed and the opening run are new.
-/

namespace H3292

open TM TM.Zone

/-! ## The reduction from any step start -/

/-- The orbit of the step map from `p0`. -/
def orbitFrom (p0 : List Bool × Nat) : Nat → TM.Zone.Res (List Bool × Nat)
  | 0 => .next p0
  | i + 1 =>
    match orbitFrom p0 i with
    | .next p => stepMap p
    | r => r

section
variable {c : Config} {n0 : Nat} {p0 : List Bool × Nat} (h0 : steps n0 c = some (S p0.1 p0.2))
include h0

theorem orbitFrom_reach : ∀ (i : Nat) (p : List Bool × Nat), orbitFrom p0 i = .next p →
    ∃ n, i ≤ n ∧ steps n c = some (S p.1 p.2) := by
  intro i
  induction i with
  | zero =>
    intro p h
    simp only [orbitFrom, TM.Zone.Res.next.injEq] at h
    subst h
    exact ⟨_, Nat.zero_le _, h0⟩
  | succ i ih =>
    intro p h
    simp only [orbitFrom] at h
    cases e : orbitFrom p0 i with
    | next y =>
      rw [e] at h
      obtain ⟨n, hn, h1⟩ := ih y e
      obtain ⟨s, hs, h2⟩ := step_next h
      exact ⟨n + s, by omega, steps_seq trans h1 h2⟩
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h

theorem halts_of_orbitFrom : ∀ i, orbitFrom p0 i = .halt → Halts trans c := by
  intro i
  induction i with
  | zero => intro h; simp [orbitFrom] at h
  | succ i ih =>
    intro h
    simp only [orbitFrom] at h
    cases e : orbitFrom p0 i with
    | next y =>
      rw [e] at h
      obtain ⟨n, _, h1⟩ := orbitFrom_reach h0 i y e
      exact halts_of_reach h1 (step_halt h)
    | halt => exact ih e
    | stuck => rw [e] at h; cases h

theorem not_halts_of_orbitFrom (h : ∀ i, ∃ p : List Bool × Nat, orbitFrom p0 i = .next p) : ¬ Halts trans c := by
  rintro ⟨n, c', h1, h2⟩
  obtain ⟨p, hp⟩ := h (n + 1)
  obtain ⟨m, hm, h3⟩ := orbitFrom_reach h0 _ p hp
  have e : m = n + ((m - n - 1) + 1) := by omega
  rw [e] at h3
  have h4 : (some _ : Option Config) = none := h3.symm.trans (steps_halt trans h1 h2 (m - n - 1))
  cases h4

/-- **The reduction from a step start.** As long as the step map answers along the orbit from `p0`, a
configuration that reaches `S p0.1 p0.2` halts iff that orbit reaches a halting step. -/
theorem halts_iff_from (h : ∀ i, orbitFrom p0 i ≠ .stuck) : Halts trans c ↔ ∃ i, orbitFrom p0 i = .halt := by
  constructor
  · intro hh
    apply Classical.byContradiction
    intro hn
    apply not_halts_of_orbitFrom h0 _ hh
    intro i
    cases e : orbitFrom p0 i with
    | next p => exact ⟨p, rfl⟩
    | halt => exact absurd ⟨i, e⟩ hn
    | stuck => exact absurd e (h i)
  · rintro ⟨i, hi⟩
    exact halts_of_orbitFrom h0 i hi

end

/-! ## Non-halting from the integer model, from any model seed -/

/-- The orbit of `mstepN` from `(ws0, N0)`. -/
def morbitFrom (ws0 : List It) (N0 : Nat) : Nat → Option (List It × Nat)
  | 0 => some (ws0, N0)
  | i + 1 => (morbitFrom ws0 N0 i).bind fun p => mstepN p.1 p.2

/-- **Non-halting from the integer model, any seed.** If `c` reaches the step start of the wall `wl ws0` with
`N0` copies of b, `ws0` is `good`, and along the orbit of `mstepN` from `(ws0, N0)` every step answers, `N` stays at
least 5 and no `K(0)` appears off the pile, then the machine does not halt from `c`. -/
theorem not_halts_of_model_from {c : Config} {n0 : Nat} {ws0 : List It} {N0 : Nat}
    (h0 : steps n0 c = some (S (wl ws0) N0)) (hg0 : good ws0 = true)
    (h : ∀ i, ∃ ws N, morbitFrom ws0 N0 i = some (ws, N) ∧ 5 ≤ N ∧ okO ws = true) : ¬ Halts trans c := by
  have key : ∀ i ws N, morbitFrom ws0 N0 i = some (ws, N) →
      good ws = true ∧ ∃ n, i ≤ n ∧ steps n c = some (S (wl ws) N) := by
    intro i
    induction i with
    | zero =>
      intro ws N e
      simp only [morbitFrom, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hg0, n0, Nat.zero_le _, h0⟩
    | succ i ih =>
      intro ws' M e
      obtain ⟨ws, N, e0, hN, -⟩ := h i
      obtain ⟨ws1, N1, e1, hM, ho⟩ := h (i + 1)
      rw [e] at e1
      simp only [Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨hg, n, hn, hr⟩ := ih ws N e0
      simp only [morbitFrom, e0, Option.bind_some] at e
      have hs := stepRes_complete ws ws' N M hg hN (by omega) e
      obtain ⟨om, orr, hm, -⟩ := mstepN_spec ws ws' N M e
      refine ⟨mstep_good ws _ ws' om orr hg hm ho, ?_⟩
      obtain ⟨m, hm1, hm2⟩ := step_ok1 ws ws' N M hs
      exact ⟨n + m, by omega, steps_seq H3292.trans hr hm2⟩
  rintro ⟨n, c', h1, h2⟩
  obtain ⟨ws, N, e, -, -⟩ := h (n + 1)
  obtain ⟨-, m, hm, h3⟩ := key (n + 1) ws N e
  have e2 : m = n + ((m - n - 1) + 1) := by omega
  rw [e2] at h3
  have h4 : (some _ : Option Config) = none := h3.symm.trans (steps_halt H3292.trans h1 h2 (m - n - 1))
  cases h4

/-- Runs `t` steps of the model from `(ws, N)`, checking `N ≥ 5` and `okO` on the way (as `mcheck`). -/
theorem mcheckFrom_ok : ∀ (t i : Nat) (ws0 : List It) (N0 : Nat) (ws : List It) (N : Nat),
    morbitFrom ws0 N0 i = some (ws, N) → mcheck t ws N = true →
    ∀ j ≤ t, ∃ ws' N', morbitFrom ws0 N0 (i + j) = some (ws', N') ∧ 5 ≤ N' ∧ okO ws' = true
  | 0, i, ws0, N0, ws, N, e, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simp only [mcheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ws, N, e, h.1, h.2⟩
  | t + 1, i, ws0, N0, ws, N, e, h, j, hj => by
    simp only [mcheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hN, ho⟩, hr⟩ := h
    cases j with
    | zero => exact ⟨ws, N, e, hN, ho⟩
    | succ j =>
      cases e2 : mstepN ws N with
      | none => rw [e2] at hr; cases hr
      | some p =>
        obtain ⟨ws', M⟩ := p
        rw [e2] at hr
        have e3 : morbitFrom ws0 N0 (i + 1) = some (ws', M) := by
          simp only [morbitFrom, e, Option.bind_some, e2]
        have := mcheckFrom_ok t (i + 1) ws0 N0 ws' M e3 hr j (by omega)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-! ## The two step starts -/

/-- Started in state B, the table reaches the step start `1 A> 0 b^51 1` after 11,136 steps. -/
theorem fromB_to_start : steps 11136 (blankCfg .B) = some (S [true] 51) := by
  have h : fsteps 11136 (FCfg.blank .B) = some ⟨[true], false :: (repl true true false 51 ++ [true]), .A⟩ := by
    decide +kernel
  have h2 := blank_reaches trans h
  have e := repl_spec true true false [true] blank 51
  refine h2.trans ?_
  simp only [FCfg.toCfg, S, app_cons, e]
  rfl

/-- Started in state C, the table reaches the step start `1 A> 0 b^52 1` after 10,980 steps. -/
theorem fromC_to_start : steps 10980 (blankCfg .C) = some (S [true] 52) := by
  have h : fsteps 10980 (FCfg.blank .C) = some ⟨[true], false :: (repl true true false 52 ++ [true]), .A⟩ := by
    decide +kernel
  have h2 := blank_reaches trans h
  have e := repl_spec true true false [true] blank 52
  refine h2.trans ?_
  simp only [FCfg.toCfg, S, app_cons, e]
  rfl

/-- The model's first 20,000 steps from either seed, checked by the kernel. -/
theorem modelB_first : ∀ j ≤ 20000, ∃ ws N, morbitFrom [] 51 j = some (ws, N) ∧ 5 ≤ N ∧ okO ws = true :=
  fun j hj => by simpa using mcheckFrom_ok 20000 0 [] 51 [] 51 rfl (by decide +kernel) j hj

theorem modelC_first : ∀ j ≤ 20000, ∃ ws N, morbitFrom [] 52 j = some (ws, N) ∧ 5 ≤ N ∧ okO ws = true :=
  fun j hj => by simpa using mcheckFrom_ok 20000 0 [] 52 [] 52 rfl (by decide +kernel) j hj

end H3292

/-! ## 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB--- (id 22465) -/

namespace H22465

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .R, .C)
  | .C, false => some (true, .L, .A)
  | .C, true => some (true, .R, .D)
  | .D, false => some (true, .L, .D)
  | .D, true => some (false, .R, .B)
  | .E, false => some (false, .L, .C)
  | .E, true => some (false, .L, .F)
  | .F, false => some (false, .L, .B)
  | .F, true => none

def text : String := "1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---"

abbrev HaltsFromBlank : Prop := TM.Halts trans (TM.blankCfg .A)

/-- This machine's states as states of 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC (with the tape mirrored). -/
def f : St → H3292.St
  | .A => .B
  | .B => .C
  | .C => .A
  | .D => .F
  | .E => .D
  | .F => .E

theorem hδ : ∀ q b, H3292.trans (f q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, f t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **The bridge**: this machine halts from blank tape iff 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC halts from
blank tape started in state B. -/
theorem halts_iff_B : HaltsFromBlank ↔ Halts H3292.trans (blankCfg H3292.St.B) := by
  have h := halts_of_map trans H3292.trans (mirrorCfg f) (step_mirrorCfg trans H3292.trans f hδ) (blankCfg .A)
  rw [show mirrorCfg f (blankCfg .A) = blankCfg (f .A) from mirrorCfg_blank f .A] at h
  exact h

/-- **The reduction**: as long as the step map answers along the orbit from (wall `1`, 51), this machine halts
from blank tape iff that orbit reaches a halting step. -/
theorem halts_iff (h : ∀ i, H3292.orbitFrom ([true], 51) i ≠ .stuck) :
    HaltsFromBlank ↔ ∃ i, H3292.orbitFrom ([true], 51) i = .halt :=
  halts_iff_B.trans (H3292.halts_iff_from H3292.fromB_to_start h)

/-- **Non-halting from the integer model**: the hypothesis of the parent machine's `not_halts_of_model`, along the
orbit of `mstepN` from the empty wall and N = 51. -/
theorem not_halts_of_model
    (h : ∀ i, ∃ ws N, H3292.morbitFrom [] 51 i = some (ws, N) ∧ 5 ≤ N ∧ H3292.okO ws = true) :
    ¬ HaltsFromBlank := by
  rw [halts_iff_B]
  exact H3292.not_halts_of_model_from H3292.fromB_to_start rfl h

end H22465

/-! ## 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA--- (id 126070) -/

namespace H126070

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .B)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .L, .D)
  | .C, false => some (true, .L, .A)
  | .C, true => some (true, .R, .E)
  | .D, false => some (true, .R, .D)
  | .D, true => some (false, .L, .A)
  | .E, false => some (false, .R, .B)
  | .E, true => some (false, .R, .F)
  | .F, false => some (false, .R, .A)
  | .F, true => none

def text : String := "1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---"

abbrev HaltsFromBlank : Prop := TM.Halts trans (TM.blankCfg .A)

/-- This machine's states as states of 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC. -/
def f : St → H3292.St
  | .A => .C
  | .B => .A
  | .C => .B
  | .D => .F
  | .E => .D
  | .F => .E

theorem hδ : ∀ q b, H3292.trans (f q) b = (trans q b).map (fun t => (t.1, t.2.1, f t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **The bridge**: this machine halts from blank tape iff 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC halts from
blank tape started in state C. -/
theorem halts_iff_C : HaltsFromBlank ↔ Halts H3292.trans (blankCfg H3292.St.C) :=
  halts_of_map trans H3292.trans (renameCfg f) (step_renameCfg trans H3292.trans f hδ) (blankCfg .A)

/-- **The reduction**: as long as the step map answers along the orbit from (wall `1`, 52), this machine halts
from blank tape iff that orbit reaches a halting step. -/
theorem halts_iff (h : ∀ i, H3292.orbitFrom ([true], 52) i ≠ .stuck) :
    HaltsFromBlank ↔ ∃ i, H3292.orbitFrom ([true], 52) i = .halt :=
  halts_iff_C.trans (H3292.halts_iff_from H3292.fromC_to_start h)

/-- **Non-halting from the integer model**, from the empty wall and N = 52. -/
theorem not_halts_of_model
    (h : ∀ i, ∃ ws N, H3292.morbitFrom [] 52 i = some (ws, N) ∧ 5 ≤ N ∧ H3292.okO ws = true) :
    ¬ HaltsFromBlank := by
  rw [halts_iff_C]
  exact H3292.not_halts_of_model_from H3292.fromC_to_start rfl h

end H126070
