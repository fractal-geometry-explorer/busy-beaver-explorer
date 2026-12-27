import TwinBounce
import P121862.Twin
import P121862.watch.End

/-!
# No break from start B: the Pascal C list question settles this machine

This machine is the slow Pascal twin M = 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF (namespace `H121862`, files copied
unchanged into `P121862/`) with its states renamed (`φt`, `TwinBounce.lean`) and **started in M's state B**.
M's own `NoBreak.lean` proves, for start A only, that the Pascal table's list hypothesis rules out every *break*
(the twin T in B with a 1 in one of the two cells ahead), and so every halt.  The same argument works from start B:

* `sim_or_breakB`: from blank tape in B, M follows T (the Pascal table 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF,
  also started in B) step for step, slowed down by at most 3, up to the first break (`Twin.lean`'s `sim_step` is
  about the tables, not the start);
* `noBreakB_of_watched`: if the watched twin (T with a state G that halts exactly at a break) started in B never
  halts, there is no break;
* `watched_start`: the watched twin from blank tape in B is, after 27 steps, the list state
  `EO [true, false, true, false] none true`, the start of the Pascal table's run from C (one step later than the
  run from C, since T's B on blank tape writes 0 and moves right into C);
* `not_halts_of_arun`: **if the list machine never fails from `EO [true, false, true, false] none true`, this
  machine never halts from blank tape.**  That is the hypothesis that also settles the Pascal holdout started in C,
  1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA--- (its `Mirror.lean`'s `not_halts_of_arun`).

Kernel only; nothing is assumed beyond the list hypothesis.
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

/-- The two runs from blank tape in B: `n` steps of the twin, `m` of M, `n ≤ m ≤ 3n`. -/
def RunB (n : Nat) (c : Config) (d : Twin.Config) : Prop :=
  Twin.steps n (blankCfg .B) = some d ∧ ∃ m, n ≤ m ∧ m ≤ 3 * n ∧ steps m (blankCfg .B) = some c

theorem sim_initB : Sim (blankCfg .B) (blankCfg .B : Twin.Config) := Sim.same _ _ _ _ rfl

/-- **From start B, a slowed-down copy until the first break** (`sim_or_break` with the start changed). -/
theorem sim_or_breakB (n : Nat) :
    (∃ c d, RunB n c d ∧ Sim c d) ∨ (∃ k, k < n ∧ ∃ c d, RunB k c d ∧ Sim c d ∧ Break d) := by
  induction n with
  | zero => exact .inl ⟨_, _, ⟨rfl, 0, Nat.le_refl _, Nat.le_refl _, rfl⟩, sim_initB⟩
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

/-- No break at any step of the twin's run from B. -/
def NoBreakB : Prop := ∀ n c d, RunB n c d → Sim c d → ¬ Break d

/-- With no break, M started in B does not halt. -/
theorem not_halts_of_noBreakB (h : NoBreakB) : ¬ Halts trans (blankCfg .B) :=
  not_halts_of_forall trans fun n => by
    rcases sim_or_breakB n with ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ | ⟨k, _, c, d, hr, hs, hb⟩
    · have e : m = n + (m - n) := by omega
      rw [e] at hc
      exact steps_le trans hc
    · exact absurd hb (h k c d hr hs)

theorem wcfg_initB : wcfg (blankCfg .B) = (blankCfg .B : Twin.Config) := rfl

/-- **If the watched twin started in B never halts, the twin's run from B has no break.** -/
theorem noBreakB_of_watched (h : ¬ Halts H75625W.trans (blankCfg .B)) : NoBreakB := by
  intro n c d hr _ hb
  have def_all : ∀ m, ∃ x, H75625W.steps m (blankCfg .B) = some x := by
    intro m
    cases hm : H75625W.steps m (blankCfg .B) with
    | none => exact absurd (halts_of_none _ m _ hm) h
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := def_all n
  have hd : wcfg x = d := by
    have := wsteps n hx
    rw [wcfg_initB, hr.1] at this
    exact (Option.some.inj this).symm
  obtain ⟨y, hy⟩ := def_all (n + 2)
  have h2 : H75625W.steps 2 x = some y := by
    have := steps_add H75625W.trans n 2 (blankCfg .B)
    simp only [H75625W.steps] at hy hx
    rw [hy, hx] at this
    simpa using this.symm
  obtain ⟨l, r, s⟩ := x
  subst hd
  obtain ⟨hB, h01⟩ := hb
  cases s <;> simp [wcfg, wst] at hB
  simp only [wcfg] at h01
  cases h0 : r 0 <;> cases h1 : r 1 <;> simp_all [H75625W.steps, TM.steps, TM.step, H75625W.trans, tail]

/-- The watched twin from blank tape in B reaches the Pascal C run's first list state after 27 steps. -/
theorem watched_start :
    H75625W.steps 27 (blankCfg .B) = some (H75625W.cfg (.EO [true, false, true, false] none true)) := by
  rfl

/-- **M started in B as a list question.** -/
theorem not_halts_B_of_arun (h : ∀ k, (H75625W.arun k (.EO [true, false, true, false] none true)).isSome) :
    ¬ Halts trans (blankCfg .B) := by
  apply not_halts_of_noBreakB
  apply noBreakB_of_watched
  rw [halts_iff_of_steps' H75625W.trans watched_start]
  exact H75625W.not_halts_of_astep _ h

end H121862

namespace H126123

open TM

/-- **The holdout as a list question.**  If the Pascal table's list machine never fails from
`EO [true, false, true, false] none true` (the hypothesis that also settles 1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---),
this machine never halts from blank tape. -/
theorem not_halts_of_arun (h : ∀ k, (H75625W.arun k (.EO [true, false, true, false] none true)).isSome) :
    ¬ HaltsFromBlank := by
  intro hh
  apply H121862.not_halts_B_of_arun h
  obtain ⟨n, c', hn, hs⟩ := hh
  have e := map_steps n (blankCfg .B)
  have hb : renameCfg φt (blankCfg .B : H121862.Config) = init := rfl
  rw [hb, show steps n init = some c' from hn] at e
  cases hm : H121862.steps n (blankCfg .B) with
  | none => rw [hm] at e; simp at e
  | some d =>
    rw [hm] at e
    simp only [Option.map_some, Option.some.injEq] at e
    refine ⟨n, d, hm, ?_⟩
    have := step_renameCfg H121862.trans trans φt is_map d
    rw [← e, hs] at this
    cases hd : TM.step H121862.trans d with
    | none => rfl
    | some x => rw [hd] at this; simp at this

end H126123
