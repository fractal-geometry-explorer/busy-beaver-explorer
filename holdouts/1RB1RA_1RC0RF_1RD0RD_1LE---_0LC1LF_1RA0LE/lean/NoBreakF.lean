import TwinBounce
import P121862.Twin
import P121862.watch.End

/-!
# After the twin's halt: from step 26,845,278 on, the list question settles this machine

This machine is the slow Pascal twin M = 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF (namespace `H121862`, files copied
unchanged into `P121862/`) with its states renamed (`φt`, `TwinBounce.lean`) and **started in M's state F**.  The Pascal
table T started in F halts after 17,825,053 steps.  M goes on there (a *break*), and at step 26,845,278 its tape is
again a right turn of the list program, `EO W none 0` with a word `W` of 3,978 letters (`restartWord`).

* `start`: M from blank tape in F is at that list state after 26,845,278 steps.  Computed with the list simulator of the
  shared library (`native_decide`).
* From there the argument of `NoBreakC.lean` in the folder of 1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD: M follows T,
  slowed down by at most 3, up to the next break (`sim_or_breakL`), and there is none as long as the watched twin runs
  (`noBreakL_of_watched`).
* `not_halts_of_arun`: **if the list machine never fails from `EO W none 0`, this machine never halts from blank tape.**
  (The near-end model in the README expects a failure after all, at a zone of about 10^15 letters, which this machine
  would survive; so this hypothesis is probably false, and the use of the file is the bound in `LongRun.lean`.)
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

/-- The lowest `n` bits of a number as a word, lowest first. -/
def bits : Nat → Nat → List Bool
  | _, 0 => []
  | x, n + 1 => x.testBit 0 :: bits (x >>> 1) n

/-- The zone at step 26,845,278, nearest letter in the lowest bit (`b = 1`); `c/restart_eo.txt`. -/
def restartWord : Nat :=
  0x4551540444050441505404041044015450454155555004544540451055055510144155415400141015540144114451504445444440010515104111440114505441051004500054441150145550515455445414145111145555151441510150414051145411015500144510111550101145014155100045001450555140510415511055450155011401154041041515441140450100101140155445515140010444410545441054440405141440411510005145010405054001105050400054404000540450451400444545011151515110415544404544400414501001451400044450100105045104004454111004411055444414400145510505104011515004441144514414500150154411105151554000511054515400455540541011111555010410015114010100505511044540040044045145454544540004014145440151044051411151510444151550544050045050504111541011051551045404040404510101140514054004040550440510001451101055545001050101055504510555111445554051551500554550111410011415541000051141001505054144111405050055050055515001010054014511545454041444101041401105154144444510400144145054454145554111400544114415514000101451451500110401141401444005111444444445

/-- The list state this run starts from. -/
def a0 : H75625W.AS := .EO (bits restartWord 3978) none false

/-- That list state as a configuration of M (states A, E, F are the same in M and T). -/
def c0 : Config := ⟨H75625W.zl2 (bits restartWord 3978) blank, cons true blank, .E⟩

/-- Two words that differ only in 0s at the end. -/
def same0 : List Bool → List Bool → Bool
  | [], b => b.all (!·)
  | a, [] => a.all (!·)
  | x :: a, y :: b => (x == y) && same0 a b

theorem app_zeros : ∀ a : List Bool, a.all (!·) = true → app a blank = blank := by
  intro a
  induction a with
  | nil => intro _; rfl
  | cons x a ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app, ih h.2, h.1]
    funext n; cases n <;> rfl

theorem same0_ok : ∀ a b : List Bool, same0 a b = true → app a blank = app b blank := by
  intro a
  induction a with
  | nil => intro b h; exact (app_zeros b (by simpa [same0] using h)).symm
  | cons x a ih =>
    intro b h
    cases b with
    | nil => exact app_zeros _ (by simpa [same0] using h)
    | cons y b =>
      simp only [same0, Bool.and_eq_true, beq_iff_eq] at h
      rw [app, app, h.1, ih b h.2]

theorem zl2_blank (w : List Bool) : H75625W.zl2 w blank = app (w.flatMap H75625W.lt2) blank := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [H75625W.zl2, H75625W.lt2, app, ih]

/-- `k` times 5,000 steps on lists; in pieces, so that the evaluation needs little memory. -/
def pieces : Nat → FCfg St → Option (FCfg St)
  | 0, c => some c
  | k + 1, c =>
    match TM.fsteps trans 5000 c with
    | none => none
    | some d => pieces k d

theorem pieces_ok : ∀ (k : Nat) (c d : FCfg St), pieces k c = some d → steps (k * 5000) c.toCfg = some d.toCfg := by
  intro k
  induction k with
  | zero => intro c d h; simp only [pieces, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    intro c d h
    simp only [pieces] at h
    cases hf : TM.fsteps trans 5000 c with
    | none => rw [hf] at h; simp at h
    | some e =>
      rw [hf] at h
      have h1 : steps 5000 c.toCfg = some e.toCfg := by
        show TM.steps trans 5000 c.toCfg = _
        rw [FCfg.steps_eq, hf]; rfl
      rw [show (k + 1) * 5000 = 5000 + k * 5000 by omega]
      exact steps_seq trans h1 (ih e d h)

/-- The first 278 steps from blank tape in F. -/
def head : FCfg St := (TM.fsteps trans 278 (FCfg.blank .F)).getD (FCfg.blank .F)

/-- `k` pieces after that, compared with E on the last 1 and the word `w` behind it. -/
def reached (k : Nat) (w : List Bool) : Bool :=
  match pieces k head with
  | some c => same0 c.l (w.flatMap H75625W.lt2) && (same0 c.r [true] && decide (c.st = .E))
  | none => false

theorem head_ok : steps 278 (blankCfg .F) = some head.toCfg := by
  apply blank_reaches trans
  decide +kernel

theorem reached_sound {k : Nat} {w : List Bool} (h : reached k w = true) :
    steps (278 + k * 5000) (blankCfg .F) = some ⟨H75625W.zl2 w blank, cons true blank, .E⟩ := by
  unfold reached at h
  cases hf : pieces k head with
  | none => rw [hf] at h; simp at h
  | some c =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 : steps (278 + k * 5000) (blankCfg .F) = some c.toCfg := steps_seq trans head_ok (pieces_ok _ _ _ hf)
    rw [h4]
    unfold FCfg.toCfg
    rw [same0_ok _ _ h1, same0_ok _ _ h2, h3, zl2_blank]
    rfl

theorem reached_ok : reached 5369 (bits restartWord 3978) = true := by native_decide

/-- The step of the restart. -/
theorem restart_step : 278 + 5369 * 5000 = 26845278 := by decide +kernel

/-- **The restart**: M from blank tape in F is at the list state after 26,845,278 steps. -/
theorem start : steps 26845278 (blankCfg .F) = some c0 :=
  restart_step ▸ reached_sound reached_ok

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

/-- **M started in F as a list question.** -/
theorem not_halts_F_of_arun (h : ∀ k, (H75625W.arun k a0).isSome) : ¬ Halts trans (blankCfg .F) := by
  rw [halts_iff_of_steps' trans start]
  exact not_halts_of_noBreakL (noBreakL_of_watched (H75625W.not_halts_of_astep _ h))

end H121862

namespace H155803

open TM

/-- **The holdout as a list question.**  If the Pascal table's list machine never fails from the state at step
26,845,278, this machine never halts from blank tape. -/
theorem not_halts_of_arun (h : ∀ k, (H75625W.arun k H121862.a0).isSome) :
    ¬ HaltsFromBlank := by
  intro hh
  apply H121862.not_halts_F_of_arun h
  obtain ⟨n, c', hn, hs⟩ := hh
  have e := map_steps n (blankCfg .F)
  have hb : renameCfg φt (blankCfg .F : H121862.Config) = init := rfl
  rw [hb, show steps n init = some c' from hn] at e
  cases hm : H121862.steps n (blankCfg .F) with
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

end H155803
