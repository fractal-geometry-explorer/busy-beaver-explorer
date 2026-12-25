import FullBlock
import TM.MovingShield

/-!
# The clock left of the seam

For the three machines with the common table (see `../README.md`). Left of the seam stands a binary counter
`counter k V`, with `V < 3 * 2^k`, on otherwise blank tape. The head comes back to it in state `B` or `D`, whatever the
right half did in between. This file proves, for every width `k`:

* `tick`: such a return adds 1 to `V` and sends the head out again in `A`, after `cost k V` steps;
* `overflow`: at `V = 3 * 2^k - 1` the counter goes to 0, gets a word `101` in front, and the head leaves in `E`;
* `tick'`, `overflow'`: with the word `101` in front the head leaves in `E` each time, until the overflow turns the
  word and the counter into `counter (k + 1) 0` and the head leaves in `A`;
* `round`: so the right half is visited exactly `3 * 2^k` times in `A`, then `3 * 2^k` times in `E`, and then the same
  begins with `k + 1`. The left half takes `120 * 2^k - 56` steps for that;
* `never_halts`: if the right half answers all these visits, the machine never halts;
* `machine1`, `machine2`, `machine3`: started on blank tape, each of the three machines reaches the beginning of the
  round `k = 1` and halts exactly if it halts from there.

So to prove that one of the three machines never halts it is enough to show that its right half answers every visit of this
schedule. That is not proved here.
-/

namespace Trio

open TM

/-- The cells of the counter, nearest first: `k` pairs of words `x01 101` (x a binary digit, lowest digit nearest), and
a top word that is `101`, `1 001` or `1 101`. -/
def cells : Nat → Nat → List Bool
  | 0, 0 => [true, false, true]
  | 0, 1 => [true, false, false, true]
  | 0, _ => [true, false, true, true]
  | k + 1, V => [true, false, V % 2 == 1, true, false, true] ++ cells k (V / 2)

def counter (k V : Nat) : Tape := app (cells k V) blank

/-- The steps of one return to the counter. -/
def cost : Nat → Nat → Nat
  | 0, 0 => 7
  | 0, 1 => 5
  | 0, _ => 11
  | k + 1, V => if V % 2 = 0 then 5 else 12 + cost k (V / 2)

/-- The states in which the head comes back over the seam. -/
def Back (q : St) : Prop := q = .B ∨ q = .D

theorem counter_even (k V : Nat) (h : V % 2 = 0) :
    counter (k + 1) V = app [true, false, false] (app [true, false, true] (counter k (V / 2))) := by
  simp [counter, cells, h]

theorem counter_odd (k V : Nat) (h : V % 2 = 1) :
    counter (k + 1) V = app [true, false, true] (app [true, false, true] (counter k (V / 2))) := by
  simp [counter, cells, h]

/-- A digit 1 lets the head through to the left. -/
theorem pass (T R : Tape) {q : St} (hq : Back q) :
    steps 6 (onL (app [true, false, true] (app [true, false, true] T)) R q) =
      some (onL T (app [true, true, false, true, true, false] R) .D) := by
  rcases hq with rfl | rfl <;> rfl

theorem tick (k : Nat) : ∀ (V : Nat) (R : Tape) (q : St), V + 1 < 3 * 2 ^ k → Back q →
    steps (cost k V) (onL (counter k V) R q) = some ⟨counter k (V + 1), R, .A⟩ := by
  induction k with
  | zero =>
    intro V R q h hq
    have : V = 0 ∨ V = 1 := by omega
    rcases this with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl
  | succ k ih =>
    intro V R q h hq
    rw [Nat.pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one V with e | e
    · rw [counter_even k V e, counter_odd k (V + 1) (by omega), (by omega : (V + 1) / 2 = V / 2)]
      simp only [cost, e, ite_true]
      rcases hq with rfl | rfl <;> rfl
    · rw [counter_odd k V e, counter_even k (V + 1) (by omega), (by omega : (V + 1) / 2 = V / 2 + 1)]
      have h1 := steps_seq trans (pass (counter k (V / 2)) R hq) (ih (V / 2) _ .D (by omega) (.inr rfl))
      have h2 : steps 6 ⟨counter k (V / 2 + 1), app [true, true, false, true, true, false] R, .A⟩ =
          some ⟨app [true, false, false] (app [true, false, true] (counter k (V / 2 + 1))), R, .A⟩ := rfl
      exact steps_congr trans (by simp [cost, e]; omega) (steps_seq trans h1 h2)

theorem overflow (k : Nat) : ∀ (V : Nat) (R : Tape) (q : St), V + 1 = 3 * 2 ^ k → Back q →
    steps (cost k V) (onL (counter k V) R q) = some ⟨app [true, false, true] (counter k 0), R, .E⟩ := by
  induction k with
  | zero =>
    intro V R q h hq
    have : V = 2 := by omega
    subst this
    rcases hq with rfl | rfl <;> rfl
  | succ k ih =>
    intro V R q h hq
    rw [Nat.pow_succ] at h
    have e : V % 2 = 1 := by omega
    rw [counter_odd k V e, counter_even k 0 rfl]
    have h1 := steps_seq trans (pass (counter k (V / 2)) R hq) (ih (V / 2) _ .D (by omega) (.inr rfl))
    have h2 : steps 6 ⟨app [true, false, true] (counter k 0), app [true, true, false, true, true, false] R, .E⟩ =
        some ⟨app [true, false, true] (app [true, false, false] (app [true, false, true] (counter k 0))), R, .E⟩ := rfl
    exact steps_congr trans (by simp [cost, e]; omega) (steps_seq trans h1 h2)

/-- The word `101` in front: the head passes it, and passes it again on its way back. -/
theorem enter (T R : Tape) {q : St} (hq : Back q) :
    steps 3 (onL (app [true, false, true] T) R q) = some (onL T (app [true, true, false] R) .D) := by
  rcases hq with rfl | rfl <;> rfl

theorem tick' (k V : Nat) (R : Tape) (q : St) (h : V + 1 < 3 * 2 ^ k) (hq : Back q) :
    steps (cost k V + 6) (onL (app [true, false, true] (counter k V)) R q) =
      some ⟨app [true, false, true] (counter k (V + 1)), R, .E⟩ := by
  have h1 := steps_seq trans (enter (counter k V) R hq) (tick k V _ .D h (.inr rfl))
  have h2 : steps 3 ⟨counter k (V + 1), app [true, true, false] R, .A⟩ =
      some ⟨app [true, false, true] (counter k (V + 1)), R, .E⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem overflow' (k V : Nat) (R : Tape) (q : St) (h : V + 1 = 3 * 2 ^ k) (hq : Back q) :
    steps (cost k V + 6) (onL (app [true, false, true] (counter k V)) R q) = some ⟨counter (k + 1) 0, R, .A⟩ := by
  have h1 := steps_seq trans (enter (counter k V) R hq) (overflow k V _ .D h (.inr rfl))
  have h2 : steps 3 ⟨app [true, false, true] (counter k 0), app [true, true, false] R, .E⟩ =
      some ⟨counter (k + 1) 0, R, .A⟩ := by rw [counter_even k 0 rfl]; rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

/-! ## The steps of a whole phase -/

/-- The steps of `n` returns, the first at `V`. -/
def total (k : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | V, n + 1 => cost k V + total k (V + 1) n

theorem total_double (k n : Nat) : ∀ V, total (k + 1) (2 * V) (2 * n) = 17 * n + total k V n := by
  induction n with
  | zero => intro V; rfl
  | succ n ih =>
    intro V
    have h := ih (V + 1)
    rw [(by omega : 2 * (V + 1) = 2 * V + 1 + 1)] at h
    rw [(by omega : 2 * (n + 1) = 2 * n + 1 + 1)]
    simp only [total, cost, h, (by omega : (2 * V) % 2 = 0), (by omega : (2 * V + 1) % 2 = 1),
      (by omega : (2 * V + 1) / 2 = V), ite_true]
    simp
    omega

theorem total_phase (k : Nat) : total k 0 (3 * 2 ^ k) + 28 = 51 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := total_double k (3 * 2 ^ k) 0
    rw [Nat.pow_succ, (by omega : 3 * (2 ^ k * 2) = 2 * (3 * 2 ^ k))]
    rw [Nat.mul_zero] at h
    omega

/-! ## Rounds -/

/-- `n` visits to the right half, all in state `s`, that take `K` steps in all and turn `X` into `Y`; each comes back in
`B` or `D`. -/
inductive Visits (s : St) : Nat → Nat → Tape → Tape → Prop where
  | zero (X) : Visits s 0 0 X X
  | succ {n K j X Y Z q} : Back q → (∀ L, steps j ⟨L, X, s⟩ = some (onL L Y q)) → Visits s n K Y Z →
      Visits s (n + 1) (j + K) X Z

theorem phaseA (k n : Nat) : ∀ (V K : Nat) (X Y : Tape), V + (n + 1) = 3 * 2 ^ k → Visits .A (n + 1) K X Y →
    steps (K + total k V (n + 1)) ⟨counter k V, X, .A⟩ = some ⟨app [true, false, true] (counter k 0), Y, .E⟩ := by
  induction n with
  | zero =>
    intro V K X Y h hv
    cases hv with
    | succ hq h1 hv =>
      cases hv
      exact steps_congr trans (by simp [total]) (steps_seq trans (h1 _) (overflow k V _ _ (by omega) hq))
  | succ n ih =>
    intro V K X Y h hv
    cases hv with
    | succ hq h1 hv =>
      have h2 := steps_seq trans (h1 _) (tick k V _ _ (by omega) hq)
      exact steps_congr trans (by simp only [total]; omega) (steps_seq trans h2 (ih (V + 1) _ _ _ (by omega) hv))

theorem phaseE (k n : Nat) : ∀ (V K : Nat) (X Y : Tape), V + (n + 1) = 3 * 2 ^ k → Visits .E (n + 1) K X Y →
    steps (K + total k V (n + 1) + 6 * (n + 1)) ⟨app [true, false, true] (counter k V), X, .E⟩ =
      some ⟨counter (k + 1) 0, Y, .A⟩ := by
  induction n with
  | zero =>
    intro V K X Y h hv
    cases hv with
    | succ hq h1 hv =>
      cases hv
      exact steps_congr trans (by simp only [total]; omega) (steps_seq trans (h1 _) (overflow' k V _ _ (by omega) hq))
  | succ n ih =>
    intro V K X Y h hv
    cases hv with
    | succ hq h1 hv =>
      have h2 := steps_seq trans (h1 _) (tick' k V _ _ (by omega) hq)
      exact steps_congr trans (by simp only [total]; omega) (steps_seq trans h2 (ih (V + 1) _ _ _ (by omega) hv))

/-- **One round of the clock, for every width `k`**: `3 * 2^k` visits in `A`, then `3 * 2^k` visits in `E`, whatever the
right half is. The left half takes `120 * 2^k - 56` steps. -/
theorem round (k : Nat) {K K' : Nat} {X Y Z : Tape} (hA : Visits .A (3 * 2 ^ k) K X Y)
    (hE : Visits .E (3 * 2 ^ k) K' Y Z) :
    steps (K + K' + (120 * 2 ^ k - 56)) ⟨counter k 0, X, .A⟩ = some ⟨counter (k + 1) 0, Z, .A⟩ := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have ht := total_phase k
  obtain ⟨n, hn⟩ : ∃ n, 3 * 2 ^ k = n + 1 := ⟨3 * 2 ^ k - 1, by omega⟩
  rw [hn] at hA hE ht
  exact steps_congr trans (by omega)
    (steps_seq trans (phaseA k n 0 K X Y (by omega) hA) (phaseE k n 0 K' Y Z (by omega) hE))

/-- If the right half answers every visit of every round, the machine never halts. -/
theorem never_halts (k : Nat) (X Y : Nat → Tape)
    (hA : ∀ j, ∃ K, Visits .A (3 * 2 ^ (k + j)) K (X j) (Y j))
    (hE : ∀ j, ∃ K, Visits .E (3 * 2 ^ (k + j)) K (Y j) (X (j + 1))) :
    ¬ Halts trans ⟨counter k 0, X 0, .A⟩ := by
  have main : ∀ j, ∃ n, j ≤ n ∧ steps n ⟨counter k 0, X 0, .A⟩ = some ⟨counter (k + j) 0, X j, .A⟩ := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.le_refl _, rfl⟩
    | succ j ih =>
      obtain ⟨n, hn, h⟩ := ih
      obtain ⟨K, hK⟩ := hA j
      obtain ⟨K', hK'⟩ := hE j
      have hp : 0 < 2 ^ (k + j) := Nat.pow_pos (by decide)
      exact ⟨_, by omega, steps_seq trans h (round (k + j) hK hK')⟩
  refine not_halts_of_forall trans fun n => ?_
  obtain ⟨m, hm, h⟩ := main n
  exact steps_le trans (b := m - n) (by rw [Nat.add_sub_cancel' hm]; exact h)

/-! ## The three machines from blank tape

In the common names they start in `D`, `E` and `A`. Each reaches `counter 1 0` within a few hundred steps, and halts
exactly if it halts from there. -/

def right1 : Tape := app [false, true, true, false, true, true, false, true, true, false, false, true, true, false,
  false, true, true, false, false, true, true, false, false, true, true, false, false, true, true] blank

def right2 : Tape := app [false, true, true, false, false, true, true, false, false, true, true] blank

def right3 : Tape := app [false, true, true] blank

theorem start1 : steps 289 (blankCfg .D) = some ⟨counter 1 0, right1, .A⟩ :=
  blank_reaches trans (c := ⟨cells 1 0, _, .A⟩) (by decide +kernel)

theorem start2 : steps 92 (blankCfg .E) = some ⟨counter 1 0, right2, .A⟩ :=
  blank_reaches trans (c := ⟨cells 1 0, _, .A⟩) (by decide +kernel)

theorem start3 : steps 40 (blankCfg .A) = some ⟨counter 1 0, right3, .A⟩ :=
  blank_reaches trans (c := ⟨cells 1 0, _, .A⟩) (by decide +kernel)

/-- `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` -/
theorem machine1 : Halts trans1 (blankCfg .A) ↔ Halts trans ⟨counter 1 0, right1, .A⟩ :=
  (halts_rename trans trans1 names1 renames1 (blankCfg .D)).trans (halts_iff_of_steps trans start1)

/-- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` -/
theorem machine2 : Halts trans2 (blankCfg .A) ↔ Halts trans ⟨counter 1 0, right2, .A⟩ :=
  (halts_rename trans trans2 names2 renames2 (blankCfg .E)).trans (halts_iff_of_steps trans start2)

/-- `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` -/
theorem machine3 : Halts trans (blankCfg .A) ↔ Halts trans ⟨counter 1 0, right3, .A⟩ :=
  halts_iff_of_steps trans start3

end Trio
