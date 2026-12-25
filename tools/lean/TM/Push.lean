import TM.Fin
import TM.Insert

/-!
# The two-word sweepers as one map on the left side

The two-word sweepers share six rows: `A0 = 1RB`, `B0 = 1LC`, `B1 = 0RE`, `C0 = 0RA`, `C1 = 0LD`, `E0 = 0LC` (`Rows`,
for a table read in the direction of 1RB0LE_1LC0RE_0RA0LD_...).  From these alone:

* call `cfg y` the configuration `y 0 [A]0 1` with blank tape on the right.  Then 7 steps lead to state D on a 0 with
  `10 y` on its left;
* a *visit* turns a left tape `y` into `y'` (`Vis`): the head starts in D on the 0 next to `y`, never goes right of
  that 0, and then leaves it to the right in state E.  If a visit turns `10 y` into `y'`, the run goes from `cfg y` to
  `cfg y'` (`push`), two cells further right;
* in each of these machines the run from blank tape is soon at some `cfg y₀` (in most `y₀ = 1`, after 8 steps).

So the run is the orbit of `y₀` under `y ↦ V(10 y)`: the machine never halts if that goes on for ever
(`not_halts_of_orbit`), and halts if a visit on the way halts (`halts_of_orbit`).  What a visit does depends on the other
rows (D0, D1, A1, E1, F0) and is left to the machine's own file. -/

namespace TM.Push

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The six rows. -/
structure Rows (A B C D E : Q) : Prop where
  a0 : δ A false = some (true, .R, B)
  b0 : δ B false = some (true, .L, C)
  b1 : δ B true = some (false, .R, E)
  c0 : δ C false = some (false, .R, A)
  c1 : δ C true = some (false, .L, D)
  e0 : δ E false = some (false, .L, C)

/-- A visit in state D turns the left tape `y` into `y'` and ends in state E. -/
def Vis (D E : Q) (y y' : Tape) : Prop := ∀ R : Tape, ∃ t,
  steps δ t ⟨y, cons false (cons false R), D⟩ = some ⟨cons false y', cons false R, E⟩

/-- The machine halts in a visit to `y`. -/
def VisH (D : Q) (y : Tape) : Prop := ∀ R : Tape, Halts δ ⟨y, cons false (cons false R), D⟩

/-- `y 0 [A]0 1` and blank tape. -/
def cfg (A : Q) (y : Tape) : Cfg Q := ⟨cons false y, cons false (cons true blank), A⟩

/-- `k` pushes lead from the left tape `y₀` to `y`. -/
inductive Orbit (D E : Q) (y₀ : Tape) : Nat → Tape → Prop
  | zero : Orbit D E y₀ 0 y₀
  | succ {k : Nat} {y y' : Tape} : Orbit D E y₀ k y → Vis δ D E (cons true (cons false y)) y' → Orbit D E y₀ (k + 1) y'

variable {δ} {A B C D E : Q}

theorem blank_eq : blank = cons false blank := by funext n; cases n <;> rfl

theorem to_visit (h : Rows δ A B C D E) (y : Tape) : steps δ 7 (cfg A y) =
    some ⟨cons true (cons false y), cons false (cons false (cons true blank)), D⟩ := by
  have e : cfg A y = ⟨cons false y, cons false (cons true (cons false (cons false blank))), A⟩ := by
    rw [← blank_eq, ← blank_eq]; rfl
  rw [e]
  simp [steps, step, h.a0, h.b0, h.b1, h.c0, h.c1, h.e0]

/-- **One push.** -/
theorem push (h : Rows δ A B C D E) {y y' : Tape} (v : Vis δ D E (cons true (cons false y)) y') :
    ∃ t, steps δ (t + 1) (cfg A y) = some (cfg A y') := by
  obtain ⟨t, ht⟩ := v (cons true blank)
  have e : steps δ 2 ⟨cons false y', cons false (cons true blank), E⟩ = some (cfg A y') := by
    simp [steps, step, h.e0, h.c0, cfg]
  exact ⟨6 + (t + 2), steps_congr δ (by omega) (steps_seq δ (to_visit h y) (steps_seq δ ht e))⟩

theorem Orbit.reaches (h : Rows δ A B C D E) {y₀ : Tape} {n : Nat} {c : Cfg Q} (hs : steps δ n c = some (cfg A y₀))
    {k : Nat} {y : Tape} (o : Orbit δ D E y₀ k y) : ∃ t, k ≤ t ∧ steps δ t c = some (cfg A y) := by
  induction o with
  | zero => exact ⟨n, Nat.zero_le _, hs⟩
  | succ _ v ih =>
    obtain ⟨t, hk, ht⟩ := ih
    obtain ⟨s, e⟩ := push h v
    exact ⟨t + (s + 1), by omega, steps_seq δ ht e⟩

/-- **If the pushes go on for ever, the machine never halts.** -/
theorem not_halts_of_orbit (h : Rows δ A B C D E) {y₀ : Tape} {n : Nat} {c : Cfg Q}
    (hs : steps δ n c = some (cfg A y₀)) (H : ∀ k, ∃ y, Orbit δ D E y₀ k y) : ¬ Halts δ c := by
  refine not_halts_of_forall δ fun m => ?_
  obtain ⟨y, o⟩ := H m
  obtain ⟨t, hk, ht⟩ := o.reaches h hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact steps_le δ ht

/-- **If a visit on the way halts, the machine halts.** -/
theorem halts_of_orbit (h : Rows δ A B C D E) {y₀ : Tape} {n : Nat} {c : Cfg Q}
    (hs : steps δ n c = some (cfg A y₀)) {k : Nat} {y : Tape} (o : Orbit δ D E y₀ k y)
    (v : VisH δ D (cons true (cons false y))) : Halts δ c := by
  obtain ⟨t, _, ht⟩ := o.reaches h hs
  obtain ⟨m, d, hd, e⟩ := v (cons true blank)
  exact ⟨_, d, steps_seq δ (steps_seq δ ht (to_visit h y)) hd, e⟩

/-! ## Tables that have the rows in a mirror -/

section Mirror

variable [DecidableEq Q]

/-- The table read in a mirror. -/
def mir {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) : Q → Bool → Option (Bool × Dir × Q) :=
  fun q b => (δ q b).map fun t => (t.1, t.2.1.flip, t.2.2)

theorem mir_steps (n : Nat) (c : Cfg Q) : steps (mir δ) n (mirrorCfg id c) = (steps δ n c).map (mirrorCfg id) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, step_mirrorCfg δ (mir δ) id (fun _ _ => rfl) c]
    cases step δ c with
    | none => rfl
    | some c' => exact ih c'

theorem halts_of_mir {q : Q} (h : Halts (mir δ) (blankCfg q)) : Halts δ (blankCfg q) := by
  rw [← show mirrorCfg id (blankCfg q) = blankCfg q from mirrorCfg_blank id q] at h
  obtain ⟨n, d, hn, hd⟩ := h
  rw [mir_steps] at hn
  cases e : steps δ n (blankCfg q) with
  | none => rw [e] at hn; cases hn
  | some c =>
    rw [e] at hn
    cases hn
    refine ⟨n, c, e, ?_⟩
    rw [step_mirrorCfg δ (mir δ) id (fun _ _ => rfl)] at hd
    cases e' : step δ c with
    | none => rfl
    | some x => rw [e'] at hd; cases hd

theorem mir_of_halts {q : Q} (h : Halts δ (blankCfg q)) : Halts (mir δ) (blankCfg q) := by
  obtain ⟨n, d, hn, hd⟩ := h
  refine ⟨n, mirrorCfg id d, ?_, ?_⟩
  · rw [← show mirrorCfg id (blankCfg q) = blankCfg q from mirrorCfg_blank id q, mir_steps, hn]; rfl
  · rw [step_mirrorCfg δ (mir δ) id (fun _ _ => rfl), hd]; rfl

end Mirror

end TM.Push
