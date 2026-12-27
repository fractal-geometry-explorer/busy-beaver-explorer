import Cert
import M83770
import M175626

/-! # The R04 pair halts together

`1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` (X, `H83770`) halts from blank tape if and only if
`1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` (Y, `H175626`) does:

* `cfgX` and `cfgY` read a configuration of J as one of X and one of Y (a mark is a 1 for X and a 0 for Y);
* every step of J is one step of X (`simX`) and one or three steps of Y (`simY`);
* J's run from `jinit` stays in the closed language of `Cert.lean`, so J can stop only in state `0` reading `1`,
  where X (in `A`, reading 1) and Y (in `F`, reading 1) both halt (`stop_ok`);
* J's start is X after one step and Y at its start.

So X halts if and only if J stops if and only if Y halts.  Kernel only (`decide`), no `native_decide`.
-/

namespace R04

open TM

theorem cert_closed : closed certL certR certS = true := by decide
theorem cert_starts : starts certL certR certS = true := by decide

/-- The tape of one machine: `f` reads each cell. -/
def mp (f : Nat → Bool) (t : JT) : Tape := fun n => f (t n)

theorem mp_cons (f : Nat → Bool) (a : Nat) (t : JT) : mp f (jcons a t) = TM.cons (f a) (mp f t) := by
  funext n; cases n <;> rfl

theorem mp_tail (f : Nat → Bool) (t : JT) : mp f (jtail t) = TM.tail (mp f t) := rfl

def px (a : Nat) : Bool := a != 0
def py (a : Nat) : Bool := a == 1

def stX : Nat → H83770.St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | 5 => .F | 6 => .F | 7 => .D | _ => .A

def stY : Nat → H175626.St
  | 0 => .F | 1 => .A | 2 => .B | 3 => .C | 4 => .D | 5 => .E | 6 => .C | 7 => .A | _ => .F

def cfgX (c : JC) : H83770.Config := ⟨mp px c.l, mp px c.r, stX c.st⟩

/-- In state 7, Y has written a 1 on the cell right of the head that J (and X) already cleared. -/
def cfgY (c : JC) : H175626.Config :=
  if c.st = 7 then ⟨mp py c.l, TM.cons (py (c.r 0)) (TM.cons true (TM.tail (TM.tail (mp py c.r)))), .A⟩
  else ⟨mp py c.l, mp py c.r, stY c.st⟩

theorem jδ_cases {s x : Nat} {t : Nat × Dir × Nat} (h : jδ s x = some t) :
    (s = 0 ∧ x = 0 ∧ t = (1, .R, 1)) ∨ (s = 1 ∧ x = 0 ∧ t = (1, .R, 2)) ∨ (s = 1 ∧ x = 1 ∧ t = (1, .R, 5)) ∨
    (s = 2 ∧ x = 0 ∧ t = (1, .L, 3)) ∨ (s = 2 ∧ x = 1 ∧ t = (2, .R, 0)) ∨ (s = 3 ∧ x = 0 ∧ t = (1, .L, 1)) ∨
    (s = 3 ∧ x = 1 ∧ t = (0, .L, 4)) ∨ (s = 4 ∧ x = 0 ∧ t = (1, .L, 5)) ∨ (s = 4 ∧ x = 1 ∧ t = (1, .L, 6)) ∨
    (s = 4 ∧ x = 2 ∧ t = (1, .L, 5)) ∨ (s = 5 ∧ x = 0 ∧ t = (0, .R, 1)) ∨ (s = 5 ∧ x = 1 ∧ t = (0, .L, 3)) ∨
    (s = 6 ∧ x = 2 ∧ t = (0, .L, 7)) ∨ (s = 7 ∧ x = 1 ∧ t = (0, .L, 4)) := by
  unfold jδ at h
  split at h <;> simp_all

/-- Every step of J is a step of X. -/
theorem simX {c c' : JC} (h : jstep c = some c') : H83770.step (cfgX c) = some (cfgX c') := by
  obtain ⟨l, r, s⟩ := c
  unfold jstep at h
  simp only at h
  cases hδ : jδ s (r 0) with
  | none => rw [hδ] at h; cases h
  | some t =>
    rw [hδ] at h
    have hc := jδ_cases hδ
    rcases hc with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ <;>
    · simp only [Option.some.injEq] at h
      subst h
      simp [TM.step, cfgX, mp, hx, px, stX, H83770.trans, mp_cons, mp_tail] <;>
      first
        | rfl
        | (funext n; cases n <;> rfl)
        | (constructor <;> funext n <;> rcases n with _ | _ | n <;> rfl)

/-- J reaches state 7 only by clearing the cell it leaves on its right. -/
def Good (c : JC) : Prop := c.st = 7 → c.r 1 = 0

theorem good_step {c c' : JC} (h : jstep c = some c') : Good c' := by
  obtain ⟨l, r, s⟩ := c
  unfold jstep at h
  simp only at h
  cases hδ : jδ s (r 0) with
  | none => rw [hδ] at h; cases h
  | some t =>
    rw [hδ] at h
    have hc := jδ_cases hδ
    rcases hc with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ <;>
    · simp only [Option.some.injEq] at h
      subst h
      intro h7
      simp_all

/-- Every step of J is one step of Y, or three (the detour: Y's `C` reads the mark's 0 and goes back over it). -/
theorem simY {c c' : JC} (hg : Good c) (h : jstep c = some c') :
    ∃ k, k ≤ 2 ∧ H175626.steps (k + 1) (cfgY c) = some (cfgY c') := by
  obtain ⟨l, r, s⟩ := c
  unfold jstep at h
  simp only at h
  cases hδ : jδ s (r 0) with
  | none => rw [hδ] at h; cases h
  | some t =>
    rw [hδ] at h
    have hc := jδ_cases hδ
    rcases hc with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩
    all_goals simp only [Option.some.injEq] at h; subst h
    case some.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
      have h1 : r 1 = 0 := hg rfl
      refine ⟨2, Nat.le_refl _, ?_⟩
      simp [H175626.steps, TM.steps, TM.step, cfgY, mp, hx, py, stY, H175626.trans]
      constructor <;> funext n <;> rcases n with _ | _ | _ | n <;> first | rfl | simp [TM.cons, h1, mp, jtail, jcons, py]
    all_goals
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp [H175626.steps, TM.steps, TM.step, cfgY, mp, hx, py, stY, H175626.trans] <;>
      first
        | rfl
        | (funext n; cases n <;> rfl)
        | (constructor <;> funext n <;> rcases n with _ | _ | n <;> rfl)
        | (constructor <;> funext n <;> rcases n with _ | _ | n <;> simp [TM.cons, TM.tail])

/-! ## The runs -/

/-- J's start is X after one step. -/
theorem startX : H83770.steps 1 H83770.init = some (cfgX jinit) := by
  simp only [H83770.steps, TM.steps, H83770.init, TM.blankCfg, TM.step, H83770.trans, cfgX, jinit, stX]
  have e1 : mp px (jcons 2 jblank) = TM.cons true TM.blank := by
    funext n; cases n <;> rfl
  have e2 : mp px jblank = TM.blank := rfl
  rw [e1, e2]; rfl

/-- J's start is Y's start. -/
theorem startY : cfgY jinit = H175626.init := by
  simp only [cfgY, jinit, stY, H175626.init, TM.blankCfg]
  have e1 : mp py (jcons 2 jblank) = TM.blank := by
    funext n; cases n <;> rfl
  have e2 : mp py jblank = TM.blank := rfl
  simp [e1, e2]

/-- After `n` steps of J: X has made `n + 1` steps and Y between `n` and `3 n`, to the matching configurations. -/
theorem run : ∀ (n : Nat) {c : JC}, jsteps n jinit = some c →
    H83770.steps (n + 1) H83770.init = some (cfgX c) ∧ Good c ∧
      ∃ m, (n ≤ m ∧ m ≤ 3 * n) ∧ H175626.steps m H175626.init = some (cfgY c)
  | 0, c, h => by
    simp only [jsteps, Option.some.injEq] at h
    subst h
    refine ⟨startX, ?_, 0, by omega, ?_⟩
    · intro h7; cases h7
    · rw [startY]; rfl
  | n + 1, c, h => by
    simp only [jsteps] at h
    cases hn : jsteps n jinit with
    | none => rw [hn] at h; cases h
    | some d =>
      rw [hn] at h
      obtain ⟨hX, hg, m, hm, hY⟩ := run n hn
      have hX1 : H83770.steps 1 (cfgX d) = some (cfgX c) := by
        simp only [H83770.steps, TM.steps, simX h]
      obtain ⟨k, hk2, hk⟩ := simY hg h
      refine ⟨TM.steps_seq H83770.trans hX hX1, good_step h, m + (k + 1), by omega,
        TM.steps_seq H175626.trans hY hk⟩

/-- J stops from `jinit`. -/
def JStops : Prop := ∃ n c, jsteps n jinit = some c ∧ jstep c = none

theorem defined_of_not_stops (h : ¬ JStops) : ∀ n, ∃ c, jsteps n jinit = some c
  | 0 => ⟨jinit, rfl⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := defined_of_not_stops h n
    cases hs : jstep c with
    | none => exact absurd ⟨n, c, hc, hs⟩ h
    | some d => exact ⟨d, by simp [jsteps, hc, hs]⟩

theorem stop_cfg {n : Nat} {c : JC} (hc : jsteps n jinit = some c) (hs : jstep c = none) :
    c.st = 0 ∧ c.r 0 = 1 :=
  stop_ok cert_closed (reach cert_closed cert_starts n hc) hs

theorem haltsX_iff : H83770.HaltsFromBlank ↔ JStops := by
  constructor
  · intro hH
    apply Classical.byContradiction
    intro hJ
    apply TM.not_halts_of_forall H83770.trans _ hH
    intro n
    obtain ⟨c, hc⟩ := defined_of_not_stops hJ n
    obtain ⟨d, hd⟩ := TM.steps_le H83770.trans (a := n) (b := 1) (run n hc).1
    exact ⟨d, hd⟩
  · rintro ⟨n, c, hc, hs⟩
    obtain ⟨h0, h1⟩ := stop_cfg hc hs
    refine ⟨n + 1, cfgX c, (run n hc).1, ?_⟩
    obtain ⟨l, r, s⟩ := c
    simp only at h0 h1
    subst h0
    simp [TM.step, cfgX, stX, mp, px, h1, H83770.trans]

theorem haltsY_iff : H175626.HaltsFromBlank ↔ JStops := by
  constructor
  · intro hH
    apply Classical.byContradiction
    intro hJ
    apply TM.not_halts_of_forall H175626.trans _ hH
    apply TM.forall_of_unbounded H175626.trans (fun m => ∃ n, n ≤ m ∧ ∃ c, jsteps n jinit = some c ∧
      H175626.steps m H175626.init = some (cfgY c))
    · intro n
      obtain ⟨c, hc⟩ := defined_of_not_stops hJ n
      obtain ⟨_, _, m, hm, hY⟩ := run n hc
      exact ⟨m, hm.1, n, hm.1, c, hc, hY⟩
    · rintro m ⟨n, _, c, _, hY⟩
      exact ⟨_, hY⟩
  · rintro ⟨n, c, hc, hs⟩
    obtain ⟨h0, h1⟩ := stop_cfg hc hs
    obtain ⟨_, _, m, _, hY⟩ := run n hc
    refine ⟨m, cfgY c, hY, ?_⟩
    obtain ⟨l, r, s⟩ := c
    simp only at h0 h1
    subst h0
    simp [TM.step, cfgY, stY, mp, py, h1, H175626.trans]

/-- **The two machines halt together.** -/
theorem halts_iff : H83770.HaltsFromBlank ↔ H175626.HaltsFromBlank :=
  haltsX_iff.trans haltsY_iff.symm

/-- **A long run of Y is a long run of X.**  Y takes at most three steps for one of X, so if Y is still running after `3 n`
steps, X is still running after `n`. -/
theorem runsX {n : Nat} (h : ∃ c, H175626.steps (3 * n) H175626.init = some c) :
    ∃ c, H83770.steps n H83770.init = some c := by
  suffices H : ∀ k ≤ n, ∃ c, jsteps k jinit = some c by
    obtain ⟨c, hc⟩ := H n (Nat.le_refl _)
    exact TM.steps_le H83770.trans (a := n) (b := 1) (run n hc).1
  intro k
  induction k with
  | zero => intro _; exact ⟨jinit, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc⟩ := ih (by omega)
    cases hs : jstep c with
    | some d => exact ⟨d, by simp [jsteps, hc, hs]⟩
    | none =>
      exfalso
      obtain ⟨h0, h1⟩ := stop_cfg hc hs
      obtain ⟨_, _, m, hm, hY⟩ := run k hc
      have hn : TM.step H175626.trans (cfgY c) = none := by
        obtain ⟨l, r, s⟩ := c
        simp only at h0 h1
        subst h0
        simp [TM.step, cfgY, stY, mp, py, h1, H175626.trans]
      have := TM.steps_halt H175626.trans hY hn (3 * n - m - 1)
      rw [show m + (3 * n - m - 1 + 1) = 3 * n by omega] at this
      obtain ⟨d, hd⟩ := h
      exact absurd (hd.symm.trans this) (by simp)

end R04
