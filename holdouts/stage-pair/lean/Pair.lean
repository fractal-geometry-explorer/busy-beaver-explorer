import Cert
import M64715
import M22247

/-! # The stage pair halts together, unless one tape shape turns up

X is `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` (`H64715`), Y is `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`
(`H22247`).  The joint machine J (`Joint.lean`, rules in `Cert.lean`) runs both on one tape:

* `cfgX` and `cfgY` read a configuration of J as one of X and one of Y;
* every rule of J is at least one step of X (`simX`) and at least one step of Y (`simY`);
* J's run from blank tape stays in the closed language `cert`, so J stops only with X in `F` and Y in `A`, reading
  either a 1, where both machines halt, or a 0 that has two more 0s on its left (`stop_cfg`).

The second place is `Exit`, a statement about X alone.  X enters `F` only from `D` reading 1, so `Exit` says that X
reads a 1 in `D` with three 0s on its left.  If that never happens, X halts if and only if Y does
(`halts_iff_of_not_exit`).  Whether it happens is open.  Kernel only, no `native_decide`.
-/

namespace StagePair

open TM

/-- Where J may stop: X in `F`, Y in `A`, reading a 1, or reading a 0 with two 0s on its left. -/
def stop (st : Nat) (L R : List Nat) : Bool :=
  st == 30 && (R.take 1 == [1] || (R.take 1 == [0] && L.take 2 == [0, 0]))

theorem cert_ok : cert.ok rules stop = true := by decide +kernel

def jinit : JC := ⟨0, jblank, jblank⟩

theorem inv_init : Inv cert jinit := by
  refine ⟨by decide +kernel, fun i => ?_, fun i => ?_⟩
  · show gram gramsL (pre 5 jblank) = true
    decide +kernel
  · show gram gramsR (pre 6 jblank) = true
    decide +kernel

/-! ## The two machines on J's tape -/

def px (a : Nat) : Bool := a == 1 || a == 2
def py (a : Nat) : Bool := a == 1 || a == 3

def stX : Nat → H64715.St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def stY : Nat → H22247.St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def mp (f : Nat → Bool) (t : JT) : Tape := fun n => f (t n)

theorem mp_japp (f : Nat → Bool) (t : JT) : ∀ w : List Nat, mp f (japp w t) = app (w.map f) (mp f t)
  | [] => rfl
  | a :: w => by
    have ih := mp_japp f t w
    funext n
    cases n with
    | zero => rfl
    | succ n => exact congrFun ih n

def cfgX (c : JC) : H64715.Config := ⟨mp px c.l, mp px c.r, stX (c.st / 6)⟩
def cfgY (c : JC) : H22247.Config := ⟨mp py c.l, mp py c.r, stY (c.st % 6)⟩

/-- Every rule is a run of X, on any tape around it. -/
theorem rules_X : ∀ ρ ∈ rules, ∀ L R : Tape,
    H64715.steps ρ.a ⟨app (ρ.lp.map px) L, app (ρ.rp.map px) R, stX (ρ.st / 6)⟩ =
      some ⟨app (ρ.ln.map px) L, app (ρ.rn.map px) R, stX (ρ.st' / 6)⟩ := by
  unfold rules
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨fun _ _ => rfl, ?_⟩

/-- Every rule is a run of Y, on any tape around it. -/
theorem rules_Y : ∀ ρ ∈ rules, ∀ L R : Tape,
    H22247.steps ρ.b ⟨app (ρ.lp.map py) L, app (ρ.rp.map py) R, stY (ρ.st % 6)⟩ =
      some ⟨app (ρ.ln.map py) L, app (ρ.rn.map py) R, stY (ρ.st' % 6)⟩ := by
  unfold rules
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨fun _ _ => rfl, ?_⟩

theorem rules_size : ∀ ρ ∈ rules, (ρ.lp.length ≤ 4 ∧ ρ.rp.length ≤ 6) ∧ 1 ≤ ρ.a ∧ 1 ≤ ρ.b := by decide +kernel

theorem mem_of_jstep {c c' : JC} {ρ : Rl} (h : jstep cert rules c = some (ρ, c')) : ρ ∈ rules := by
  unfold jstep at h
  split at h
  · cases h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ List.mem_of_find?_eq_some hf

theorem sim {c c' : JC} {ρ : Rl} (h : jstep cert rules c = some (ρ, c')) :
    H64715.steps ρ.a (cfgX c) = some (cfgX c') ∧ H22247.steps ρ.b (cfgY c) = some (cfgY c') ∧ 1 ≤ ρ.a ∧ 1 ≤ ρ.b := by
  have hs := rules_size ρ (mem_of_jstep h)
  obtain ⟨hm, L, R, rfl, rfl⟩ := jstep_words h hs.1
  simp only [cfgX, cfgY, mp_japp]
  exact ⟨rules_X ρ hm _ _, rules_Y ρ hm _ _, hs.2⟩

/-! ## The runs -/

/-- `n` rules of J from blank tape. -/
def jrun : Nat → Option JC
  | 0 => some jinit
  | n + 1 => (jrun n).bind (fun c => (jstep cert rules c).map (·.2))

theorem run : ∀ (n : Nat) {c : JC}, jrun n = some c → (Inv cert c ∧ Small c) ∧
    (∃ m, n ≤ m ∧ H64715.steps m H64715.init = some (cfgX c)) ∧
      ∃ m, n ≤ m ∧ H22247.steps m H22247.init = some (cfgY c)
  | 0, c, h => by
    simp only [jrun, Option.some.injEq] at h
    subst h
    exact ⟨⟨inv_init, fun _ => (by decide : 0 < 4), fun _ => (by decide : 0 < 4)⟩, ⟨0, Nat.le_refl _, rfl⟩, ⟨0, Nat.le_refl _, rfl⟩⟩
  | n + 1, c, h => by
    simp only [jrun] at h
    cases hn : jrun n with
    | none => rw [hn] at h; cases h
    | some d =>
      rw [hn] at h
      obtain ⟨⟨hi, h4⟩, ⟨m, hm, hX⟩, ⟨m', hm', hY⟩⟩ := run n hn
      simp only [Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨⟨ρ, c'⟩, hs, rfl⟩ := h
      obtain ⟨sX, sY, ha, hb⟩ := sim hs
      exact ⟨hi.step cert_ok h4 hs, ⟨m + ρ.a, by omega, TM.steps_seq _ hX sX⟩,
        ⟨m' + ρ.b, by omega, TM.steps_seq _ hY sY⟩⟩

/-- J stops. -/
def JStops : Prop := ∃ n c, jrun n = some c ∧ jstep cert rules c = none

theorem defined_of_not_stops (h : ¬ JStops) : ∀ n, ∃ c, jrun n = some c
  | 0 => ⟨jinit, rfl⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := defined_of_not_stops h n
    cases hs : jstep cert rules c with
    | none => exact absurd ⟨n, c, hc, hs⟩ h
    | some d => exact ⟨d.2, by simp [jrun, hc, hs]⟩

/-- X reaches state `F` on a 0 that has two more 0s on its left. -/
def Exit : Prop := ∃ n c, H64715.steps n H64715.init = some c ∧ c.st = .F ∧ c.r 0 = false ∧ c.l 0 = false ∧ c.l 1 = false

theorem stop_cfg {n : Nat} {c : JC} (hc : jrun n = some c) (hs : jstep cert rules c = none) :
    c.st = 30 ∧ (c.r 0 = 1 ∨ (c.r 0 = 0 ∧ c.l 0 = 0 ∧ c.l 1 = 0)) := by
  have h := (run n hc).1.1.stops cert_ok hs
  simp only [stop, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have e1 : (pre (cert.kr + 1) c.r).take 1 = [c.r 0] := rfl
  have e2 : (pre cert.kl c.l).take 2 = [c.l 0, c.l 1] := rfl
  rw [e1, e2] at h
  simpa using h.2

theorem not_halts_of_not_stops (h : ¬ JStops) : ¬ H64715.HaltsFromBlank ∧ ¬ H22247.HaltsFromBlank := by
  constructor
  · apply TM.not_halts_of_forall
    apply TM.forall_of_unbounded _ (fun m => ∃ c, H64715.steps m H64715.init = some c)
    · intro n
      obtain ⟨c, hc⟩ := defined_of_not_stops h n
      obtain ⟨m, hm, hX⟩ := (run n hc).2.1
      exact ⟨m, hm, _, hX⟩
    · exact fun _ h => h
  · apply TM.not_halts_of_forall
    apply TM.forall_of_unbounded _ (fun m => ∃ c, H22247.steps m H22247.init = some c)
    · intro n
      obtain ⟨c, hc⟩ := defined_of_not_stops h n
      obtain ⟨m, hm, hY⟩ := (run n hc).2.2
      exact ⟨m, hm, _, hY⟩
    · exact fun _ h => h

/-- Either both machines halt, or neither does, or X meets the exit shape. -/
theorem trichotomy : (H64715.HaltsFromBlank ∧ H22247.HaltsFromBlank) ∨
    (¬ H64715.HaltsFromBlank ∧ ¬ H22247.HaltsFromBlank) ∨ Exit := by
  by_cases hJ : JStops
  · obtain ⟨n, c, hc, hs⟩ := hJ
    obtain ⟨h0, h1⟩ := stop_cfg hc hs
    obtain ⟨_, ⟨m, _, hX⟩, ⟨m', _, hY⟩⟩ := run n hc
    rcases h1 with h1 | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨⟨m, _, hX, ?_⟩, ⟨m', _, hY, ?_⟩⟩
      · simp [TM.step, cfgX, h0, stX, mp, px, h1, H64715.trans]
      · simp [TM.step, cfgY, h0, stY, mp, py, h1, H22247.trans]
    · refine Or.inr (Or.inr ⟨m, _, hX, ?_, ?_, ?_, ?_⟩)
      · simp [cfgX, h0, stX]
      · simp [cfgX, mp, px, h1]
      · simp [cfgX, mp, px, h2]
      · simp [cfgX, mp, px, h3]
  · exact Or.inr (Or.inl (not_halts_of_not_stops hJ))

/-- **The two machines halt together, unless X meets the exit shape.** -/
theorem halts_iff_of_not_exit (h : ¬ Exit) : H64715.HaltsFromBlank ↔ H22247.HaltsFromBlank := by
  rcases trichotomy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | he
  · exact ⟨fun _ => hy, fun _ => hx⟩
  · exact ⟨fun k => absurd k hx, fun k => absurd k hy⟩
  · exact absurd he h

end StagePair

#print axioms StagePair.halts_iff_of_not_exit
