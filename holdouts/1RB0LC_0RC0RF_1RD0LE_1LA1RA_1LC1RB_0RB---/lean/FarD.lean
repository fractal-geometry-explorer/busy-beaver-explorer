import FrontSim
import RoundD
import StartForm

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---, the run from state D: past the end of the first gate

`farRun` puts the pieces together:

1. rounds with the first front (`RoundD.lean`), until the first gate has only a few words left.  `peel` gives what the
   operations make of the first two gates, and the operations for the part behind them;
2. a stretch in which the front is run exactly (`FrontSim.lean`), those two gates now being cells of the front.  It ends
   in a start form with a longer front: the second gate has gone into it;
3. rounds with this front.

All operations on the part behind the two gates are then one list, which `nestRun` works out.
-/

namespace H104920

open TM

/-! ## The first gate behind the front, with its state at the end -/

/-- `gateRun` that also gives the gate afterwards. -/
def gateRunS : List Op → GState → List Op → Option (GState × List Op)
  | [], s, acc => some (s, acc)
  | o :: os, s, acc =>
    match gateStep o s acc with
    | none => none
    | some (s, acc) => gateRunS os s acc

theorem gateRunS_sound : ∀ (os : List Op) {s s' : GState} {acc acc' : List Op}, gateRunS os s acc = some (s', acc') →
    ∀ {Y₀ Y' : Tape}, ZZ Y₀ → ∀ {m : Nat}, RunR acc' Y₀ Y' m →
    ∃ Y m₁ m₂, RunR acc Y₀ Y m₁ ∧ Run os (s.tape Y) (s'.tape Y') m₂ ∧ m = m₁ + m₂
  | [], s, _, _, _, h, _, Y', _, m, hr => by
    simp only [gateRunS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Y', m, 0, hr, ⟨rfl, rfl⟩, rfl⟩
  | o :: os, s, s', acc, acc', h, _, Y', h0, m, hr => by
    simp only [gateRunS] at h
    split at h
    · cases h
    · next s₁ acc₁ h₁ =>
      obtain ⟨Y, m₁, m₂, h2, h3, rfl⟩ := gateRunS_sound os h h0 hr
      obtain ⟨Y₁, p₁, p₂, h4, h5, rfl⟩ := gateStep_sound h₁ h0 h2
      exact ⟨Y₁, p₁, p₂ + m₂, h4, ⟨_, p₂, m₂, h5, h3, rfl⟩, by omega⟩

/-- The operations on an end of the tape that becomes a gate: this gate afterwards, the operations for the new end
`eT 1 0` behind it, and the bound so far. -/
def peel (os : List Op) (n i : Nat) : Option (GState × List Op × Nat) :=
  match endRun os n i 0 with
  | some (.split g os b) =>
    match gateRunS os ⟨g, true, .none⟩ [] with
    | some (s, acc) => some (s, acc.reverse, b)
    | none => none
  | _ => none

theorem peel_sound {os os' : List Op} {n i b : Nat} {s : GState} (hn : 1 ≤ n) (h : peel os n i = some (s, os', b))
    {Y' : Tape} {m : Nat} (hr : Run os' (eT 1 0) Y' m) : ∃ m', Run os (eT n i) (s.tape Y') m' ∧ m' = b + m := by
  unfold peel at h
  split at h
  · next g os₁ b₁ h₁ =>
    split at h
    · next s₁ acc h₂ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨Y, m₁, m₂, ⟨h4, h5⟩, h6, rfl⟩ := gateRunS_sound os₁ h₂ (eT_zz (by omega) 0) (run_of_reverse _ hr)
      subst h4; subst h5
      obtain ⟨m', h7, e⟩ := endRun_sound os n i 0 _ hn h₁ _ _ h6
      exact ⟨m', h7, by omega⟩
    · cases h
  · cases h

/-! ## The front with two gates as cells -/

/-- The left side of the start form. -/
def frontL (k : Nat) : List Bool := [true, false, true, true] ++ reps k [false, true, true, true] []

/-- The start form with two gates of `a` and `b` words (flags 0) as cells of the front. -/
def frontOf (k a b : Nat) : Front :=
  ⟨frontL k, [false, false, true, true, true, false] ++ reps a w ([false] ++ reps b w [false]), .B, []⟩

theorem app_frontL (k : Nat) :
    app (frontL k) blank = cons true (cons false (cons true (cons true (rep k [false, true, true, true] blank)))) := by
  rw [frontL, ← app_app, app_reps]; rfl

theorem frontOf_cfg (k a b : Nat) {Y : Tape} (hY : ZZ Y) :
    (frontOf k a b).cfg Y = startD k (gT a false .none (gT b false .none Y)) := by
  obtain ⟨X, rfl⟩ := hY
  unfold Front.cfg startD frontOf
  rw [app_frontL]
  dsimp only
  rw [← app_app, app_reps, ← app_app, app_reps]
  cases b <;> rfl

/-- The front at a start form again: its length, and the words of the part behind that are cells of the front. -/
def Front.isStart (s : Front) (k j : Nat) : Bool :=
  s.q = .B ∧ s.l = frontL k ∧ s.r = [false, false, true, true, true, false] ++ reps j w []

theorem Front.isStart_cfg {s : Front} {k j : Nat} (h : s.isStart k j = true) (W : Tape) :
    s.cfg W = startD k (rep j w W) := by
  obtain ⟨l, r, q, acc⟩ := s
  simp only [Front.isStart, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  unfold Front.cfg startD
  rw [app_frontL]
  dsimp only
  rw [← app_app, app_reps]
  rfl

/-! ## All together -/

/-- From the start form with a front of `2 i + 8` words and the end `eT n t` behind it: `r` rounds, `N` steps of the
front, which must end in a start form with a front of `2 i' + 8` words, and `r'` rounds.  The bound for the steps. -/
def farRun (i r n t N i' r' : Nat) : Option Nat :=
  match peel (rounds i r) n t with
  | some (⟨a, false, .none⟩, os, b₁) =>
    match peel os 1 0 with
    | some (⟨b, false, .none⟩, os, b₂) =>
      match (frontOf (2 * (i + r) + 8) a b).run N with
      | some s =>
        if s.isStart (2 * i' + 8) 0 then nestRun 1000000 (os ++ (s.acc.reverse ++ rounds i' r')) 1 0 (b₁ + b₂) else none
      | none => none
    | _ => none
  | _ => none

theorem Run.zz : ∀ {os : List Op} {W W' : Tape} {m : Nat}, Run os W W' m → ZZ W → ZZ W'
  | [], _, _, _, h, hz => h.1 ▸ hz
  | _ :: _, _, _, _, ⟨_, _, _, h, h2, _⟩, _ => Run.zz h2 h.zz

theorem farRun_sound {i r n t N i' r' B : Nat} (hn : 1 ≤ n) (h : farRun i r n t N i' r' = some B) :
    ∃ m c, B ≤ m ∧ steps m (startD (2 * i + 8) (eT n t)) = some c := by
  unfold farRun at h
  split at h
  · next a os b₁ h₁ =>
    split at h
    · next b os₂ b₂ h₂ =>
      split at h
      · next s h₃ =>
        split at h
        · next h₄ =>
          obtain ⟨W', m, hr, rfl⟩ := nestRun_sound _ _ _ _ _ _ (by omega) h
          obtain ⟨Y, m₁, m₂, r1, r2, rfl⟩ := run_split _ _ hr
          obtain ⟨Z, p₁, p₂, r3, r4, rfl⟩ := run_split _ _ r2
          have hY : ZZ Y := Run.zz r1 (eT_zz (by omega) 0)
          obtain ⟨V, q₁, q₂, k₂, ⟨e1, e2⟩, rfl, hk, s2⟩ := Front.run_leads N h₃ hY (run_of_reverse _ r3)
          subst e1; subst e2
          obtain ⟨u₂, r5, rfl⟩ := peel_sound (by omega) h₂ r1
          obtain ⟨u₁, r6, rfl⟩ := peel_sound hn h₁ r5
          obtain ⟨k₁, hk1, s1⟩ := rounds_sound r i r6
          obtain ⟨k₃, hk3, s3⟩ := rounds_sound r' i' r4
          rw [Front.isStart_cfg h₄, frontOf_cfg _ _ _ hY] at s2
          exact ⟨k₁ + (k₂ + k₃), _, by omega, steps_seq trans s1 (steps_seq trans s2 s3)⟩
        · cases h
      · cases h
    · cases h
  · cases h

end H104920
