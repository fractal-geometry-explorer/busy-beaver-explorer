import TwinBounce
import P121862.Twin
import P121862.watch.End

/-!
# No break from start C: the list question settles this machine

This machine is the slow twin M = 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF (namespace `H121862`, files copied
unchanged into `P121862/`) read in a mirror (`φt`, `TwinBounce.lean`) and **started in M's state C**.  M's own
`NoBreak.lean` proves, for start A only, that the Pascal table's list hypothesis rules out every *break* (the twin T
in B with a 1 in one of the two cells ahead), and so every halt.  Here the same argument starts at a list state:

* `start`: M from blank tape in C is, after 28 steps, in E on the configuration of the list state
  `EO [true, false, true, false] none false`, the twin's E on the same tape (`Sim.same`);
* `sim_or_breakL`: from there M follows T, started on that configuration, slowed down by at most 3, up to the first
  break (`Twin.lean`'s `sim_step` is about the tables, not the start);
* `noBreakL_of_watched`: if the watched twin (T with a state G that halts exactly at a break) never halts from that
  list state, there is no break; and it does not halt if the list machine never fails (`not_halts_of_astep`);
* `not_halts_of_arun`: **if the list machine never fails from `EO [true, false, true, false] none false`, this
  machine never halts from blank tape.**

This list state is this machine's own: no other holdout of the Pascal tables starts there.  Kernel only; nothing is
assumed beyond the list hypothesis.
-/

namespace H121862

open TM

/-- The watched twin's states read as the twin's: G is C. -/
def wst : H75625W.St → Twin.St
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .E => .E
  | .F => .F
  | .G => .C

/-- A configuration of the watched twin read as one of the twin. -/
def wcfg (c : H75625W.Config) : Twin.Config := ⟨c.l, c.r, wst c.st⟩

/-- One step of the watched twin is one step of the twin. -/
theorem wstep {c c' : H75625W.Config} (h : H75625W.step c = some c') : Twin.step (wcfg c) = some (wcfg c') := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hx : r 0 <;>
    simp [H75625W.step, TM.step, H75625W.trans, hx] at h <;> subst h <;>
    simp [Twin.step, TM.step, Twin.trans, wcfg, wst, hx]

/-- **The watched twin runs the twin's run.** -/
theorem wsteps (n : Nat) : ∀ {c c' : H75625W.Config}, H75625W.steps n c = some c' →
    Twin.steps n (wcfg c) = some (wcfg c') := by
  induction n with
  | zero => intro c c' h; simp at h; subst h; rfl
  | succ n ih =>
    intro c c' h
    cases hs : H75625W.step c with
    | none => simp [H75625W.steps, TM.steps, hs] at h
    | some d =>
      rw [H75625W.steps, TM.steps_succ_of_step _ n hs] at h
      rw [Twin.steps, TM.steps_succ_of_step _ n (wstep hs)]
      exact ih h

theorem steps_add {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (a b : Nat) :
    ∀ c, TM.steps δ (a + b) c = (TM.steps δ a c).bind (TM.steps δ b) := by
  induction a with
  | zero => intro c; simp [TM.steps]
  | succ a ih =>
    intro c
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    cases hs : TM.step δ c with
    | none => simp [TM.steps, hs]
    | some d => rw [TM.steps_succ_of_step δ _ hs, TM.steps_succ_of_step δ _ hs]; exact ih d

/-- A run that is not defined ends in a halt. -/
theorem halts_of_none {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (n : Nat) :
    ∀ c, TM.steps δ n c = none → TM.Halts δ c := by
  induction n with
  | zero => intro c h; simp [TM.steps] at h
  | succ n ih =>
    intro c h
    cases hs : TM.step δ c with
    | none => exact ⟨0, c, rfl, hs⟩
    | some d =>
      rw [TM.steps_succ_of_step δ n hs] at h
      obtain ⟨m, c', h1, h2⟩ := ih d h
      exact ⟨m + 1, c', by rw [TM.steps_succ_of_step δ m hs]; exact h1, h2⟩

/-- The list state this run starts from. -/
abbrev a0 : H75625W.AS := .EO [true, false, true, false] none false

/-- That list state as a configuration of M (states A, E, F are the same in M and T). -/
def c0 : Config := ⟨H75625W.zl2 [true, false, true, false] (H75625W.Zt none false), cons true blank, .E⟩

/-- **The first right turn**: M from blank tape in C reaches it after 28 steps. -/
theorem start : steps 28 (blankCfg .C) = some c0 := by rfl

theorem wcfg_a0 : wcfg (H75625W.cfg a0) = (⟨c0.l, c0.r, .E⟩ : Twin.Config) := rfl

/-- The two runs from the list state: `n` steps of the twin, `m` of M, `n ≤ m ≤ 3n`. -/
def RunL (n : Nat) (c : Config) (d : Twin.Config) : Prop :=
  Twin.steps n ⟨c0.l, c0.r, .E⟩ = some d ∧ ∃ m, n ≤ m ∧ m ≤ 3 * n ∧ steps m c0 = some c

theorem sim_c0 : Sim c0 ⟨c0.l, c0.r, .E⟩ := Sim.same _ _ _ _ rfl

/-- **A slowed-down copy until the first break**, from the list state. -/
theorem sim_or_breakL (n : Nat) :
    (∃ c d, RunL n c d ∧ Sim c d) ∨ (∃ k, k < n ∧ ∃ c d, RunL k c d ∧ Sim c d ∧ Break d) := by
  induction n with
  | zero => exact .inl ⟨_, _, ⟨rfl, 0, Nat.le_refl _, Nat.le_refl _, rfl⟩, sim_c0⟩
  | succ n ih =>
    rcases ih with ⟨c, d, ⟨hd, m, h₁, h₂, hc⟩, hs⟩ | ⟨k, hk, h⟩
    · by_cases hb : Break d
      · exact .inr ⟨n, Nat.lt_succ_self n, c, d, ⟨hd, m, h₁, h₂, hc⟩, hs, hb⟩
      · obtain ⟨d', hd', c', hc', hs'⟩ := sim_step hs hb
        refine .inl ⟨c', d', ⟨?_, ?_⟩, hs'⟩
        · exact steps_seq Twin.trans hd (by simp [TM.steps, hd'] : TM.steps Twin.trans 1 d = some d')
        · rcases hc' with hc' | hc'
          · exact ⟨m + 1, by omega, by omega, steps_seq trans hc hc'⟩
          · exact ⟨m + 3, by omega, by omega, steps_seq trans hc hc'⟩
    · exact .inr ⟨k, Nat.lt_succ_of_lt hk, h⟩

/-- No break at any step of the twin's run from the list state. -/
def NoBreakL : Prop := ∀ n c d, RunL n c d → Sim c d → ¬ Break d

theorem not_halts_of_noBreakL (h : NoBreakL) : ¬ Halts trans c0 :=
  not_halts_of_forall trans fun n => by
    rcases sim_or_breakL n with ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ | ⟨k, _, c, d, hr, hs, hb⟩
    · have e : m = n + (m - n) := by omega
      rw [e] at hc
      exact steps_le trans hc
    · exact absurd hb (h k c d hr hs)

/-- **If the watched twin never halts from the list state, the twin's run from there has no break.** -/
theorem noBreakL_of_watched (h : ¬ Halts H75625W.trans (H75625W.cfg a0)) : NoBreakL := by
  intro n c d hr _ hb
  have def_all : ∀ m, ∃ x, H75625W.steps m (H75625W.cfg a0) = some x := by
    intro m
    cases hm : H75625W.steps m (H75625W.cfg a0) with
    | none => exact absurd (halts_of_none _ m _ hm) h
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := def_all n
  have hd : wcfg x = d := by
    have := wsteps n hx
    rw [wcfg_a0, hr.1] at this
    exact (Option.some.inj this).symm
  obtain ⟨y, hy⟩ := def_all (n + 2)
  have h2 : H75625W.steps 2 x = some y := by
    have := steps_add H75625W.trans n 2 (H75625W.cfg a0)
    simp only [H75625W.steps] at hy hx
    rw [hy, hx] at this
    simpa using this.symm
  obtain ⟨l, r, s⟩ := x
  subst hd
  obtain ⟨hB, h01⟩ := hb
  cases s <;> simp [wcfg, wst] at hB
  simp only [wcfg] at h01
  cases h0 : r 0 <;> cases h1 : r 1 <;> simp_all [H75625W.steps, TM.steps, TM.step, H75625W.trans, tail]

/-- **M started in C as a list question.** -/
theorem not_halts_C_of_arun (h : ∀ k, (H75625W.arun k a0).isSome) : ¬ Halts trans (blankCfg .C) := by
  rw [halts_iff_of_steps' trans start]
  exact not_halts_of_noBreakL (noBreakL_of_watched (H75625W.not_halts_of_astep _ h))

end H121862

namespace H50114

open TM

/-- **The holdout as a list question.**  If the Pascal table's list machine never fails from
`EO [true, false, true, false] none false`, this machine never halts from blank tape. -/
theorem not_halts_of_arun (h : ∀ k, (H75625W.arun k (.EO [true, false, true, false] none false)).isSome) :
    ¬ HaltsFromBlank := by
  intro hh
  apply H121862.not_halts_C_of_arun h
  obtain ⟨n, c', hn, hs⟩ := hh
  have e := map_steps n (blankCfg .C)
  have hb : mirrorCfg φt (blankCfg .C : H121862.Config) = init := by
    exact mirrorCfg_blank φt .C
  rw [hb, show steps n init = some c' from hn] at e
  cases hm : H121862.steps n (blankCfg .C) with
  | none => rw [hm] at e; simp at e
  | some d =>
    rw [hm] at e
    simp only [Option.map_some, Option.some.injEq] at e
    refine ⟨n, d, hm, ?_⟩
    have := step_mirrorCfg H121862.trans trans φt is_map d
    rw [← e, hs] at this
    cases hd : TM.step H121862.trans d with
    | none => rfl
    | some x => rw [hd] at this; simp at this

end H50114
