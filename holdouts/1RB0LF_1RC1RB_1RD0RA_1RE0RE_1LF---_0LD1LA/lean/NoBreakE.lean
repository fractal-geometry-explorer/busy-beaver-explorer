import TwinE
import P58953.watch.Start

/-!
# No break: the partner's list question settles this machine too

`TwinE.lean` proves that this machine (1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA, "M") follows its partner
1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF ("P") step for step until the first *break*, P in D with a 1 in one of
the two cells ahead, and that neither halts if no break ever comes (`not_halts_of_noBreak`).  The halting
transitions do not correspond: P halts on `D> 1`, M on `D> 0 1` (in P's terms).  So a proof that P never halts does
not by itself say that M never halts.

P's non-halting has been reduced to one question about a list program (`not_halts_of_arun` in P's `Start.lean`:
if `arun k (.EO [true, false, true, false, false, false] none true)` is defined for every `k`, P never halts from
blank tape).  This file shows that the same hypothesis also rules out every break, so it settles M as well.  It is
the port of the slow twin's `NoBreak.lean` (which does this for the start in state A) to the start in state E:

* `P58953/watch/Machine.lean` is P with a seventh state G watching the cell after `D> 0`: it halts exactly at a
  break.
* `P58953/watch/*.lean` are P's own files, copied unchanged by `py/port_watchE.py`; they check for the watched table,
  so `H58953W.not_halts_of_arun` holds with the same list program (`H58953W.arun` is P's `arun`, word for word, and
  the watched table reaches the same first right turn at step 48).
* `wsteps`: the watched partner runs P's run (G read as E).  `noBreak_of_watched`: if the watched partner never
  halts, P's run has no break.  `not_halts_of_arun`: under the list hypothesis neither M nor P halts from blank tape.
-/

namespace H139893

open TM

/-- The watched partner's states read as the partner's: G is E. -/
def wst : H58953W.St → Twin.St
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .E => .E
  | .F => .F
  | .G => .E

/-- A configuration of the watched partner read as one of the partner. -/
def wcfg (c : H58953W.Config) : Twin.Config := ⟨c.l, c.r, wst c.st⟩

/-- One step of the watched partner is one step of the partner. -/
theorem wstep {c c' : H58953W.Config} (h : H58953W.step c = some c') : Twin.step (wcfg c) = some (wcfg c') := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hx : r 0 <;>
    simp [H58953W.step, TM.step, H58953W.trans, hx] at h <;> subst h <;>
    simp [Twin.step, H58953.step, TM.step, H58953.trans, wcfg, wst, hx]

/-- **The watched partner runs the partner's run.** -/
theorem wsteps (n : Nat) : ∀ {c c' : H58953W.Config}, H58953W.steps n c = some c' →
    Twin.steps n (wcfg c) = some (wcfg c') := by
  induction n with
  | zero => intro c c' h; simp at h; subst h; rfl
  | succ n ih =>
    intro c c' h
    cases hs : H58953W.step c with
    | none => simp [H58953W.steps, TM.steps, hs] at h
    | some d =>
      rw [H58953W.steps, TM.steps_succ_of_step _ n hs] at h
      rw [Twin.steps, H58953.steps, TM.steps_succ_of_step _ n (wstep hs)]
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

theorem wcfg_init : wcfg H58953W.init = Twin.init := rfl

/-- **If the watched partner never halts, the partner's run has no break.** -/
theorem noBreak_of_watched (h : ¬ H58953W.HaltsFromBlank) : NoBreak := by
  intro n c d hr _ hb
  have def_all : ∀ m, ∃ x, H58953W.steps m H58953W.init = some x := by
    intro m
    cases hm : H58953W.steps m H58953W.init with
    | none => exact absurd (halts_of_none _ m _ hm) h
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := def_all n
  have hd : wcfg x = d := by
    have := wsteps n hx
    rw [wcfg_init, hr.1] at this
    exact (Option.some.inj this).symm
  obtain ⟨y, hy⟩ := def_all (n + 2)
  have h2 : H58953W.steps 2 x = some y := by
    have := steps_add H58953W.trans n 2 H58953W.init
    simp only [H58953W.steps] at hy hx
    rw [hy, hx] at this
    simpa using this.symm
  obtain ⟨l, r, s⟩ := x
  subst hd
  obtain ⟨hD, h01⟩ := hb
  cases s <;> simp [wcfg, wst] at hD
  simp only [wcfg] at h01
  cases h0 : r 0 <;> cases h1 : r 1 <;> simp_all [H58953W.steps, TM.steps, TM.step, H58953W.trans, tail]

/-- **Under the partner's list hypothesis neither machine halts.**  `H58953W.arun` is the partner's `arun`, copied
word for word; so the statement that settles 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF (its `not_halts_of_arun`)
settles 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA too. -/
theorem not_halts_of_arun
    (h : ∀ k, (H58953W.arun k (.EO [true, false, true, false, false, false] none true)).isSome) :
    ¬ HaltsFromBlank ∧ ¬ H58953.HaltsFromBlank :=
  not_halts_of_noBreak (noBreak_of_watched (H58953W.not_halts_of_arun h))

end H139893
