import Letters

/-!
# Many calls at once: the doubler and the digit

`Calls n w w'`: `n` calls one after the other turn `w` into `w'`.  The doubler `1010` takes any number of calls and
passes twice as many on (`calls_D`).  The digit `100 → 010 → 110 → 100` passes 1, 0, 1 calls in its three phases
(`calls_digit`), two for every three: the base 3/2 of this machine.  Both hold for every word behind them.
-/

namespace H3919

open TM

inductive Calls : Nat → Tape → Tape → Prop
  | zero (w : Tape) : Calls 0 w w
  | succ {n : Nat} {w w₁ w₂ : Tape} : Call w w₁ → Calls n w₁ w₂ → Calls (n + 1) w w₂

theorem Calls.one {w w' : Tape} (h : Call w w') : Calls 1 w w' := .succ h (.zero _)

theorem Calls.trans : ∀ {m n : Nat} {u v w : Tape}, Calls m u v → Calls n v w → Calls (m + n) u w
  | _, _, _, _, _, .zero _, h => by simpa using h
  | _, _, _, _, _, .succ c h₁, h₂ => by
    have := Calls.succ c (Calls.trans h₁ h₂)
    simpa [Nat.add_right_comm] using this

theorem Calls.split : ∀ {m n : Nat} {u w : Tape}, Calls (m + n) u w → ∃ v, Calls m u v ∧ Calls n v w
  | 0, _, u, _, h => ⟨u, .zero u, by simpa using h⟩
  | m + 1, n, _, _, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ c h' =>
      obtain ⟨v, h₁, h₂⟩ := Calls.split h'
      exact ⟨v, .succ c h₁, h₂⟩

/-- **The doubler**: `k` calls on `1010 X` pass `2k` calls to `X`. -/
theorem calls_D : ∀ (k : Nat) {X Y : Tape}, Calls (2 * k) X Y →
    Calls k (app [true, false, true, false] X) (app [true, false, true, false] Y)
  | 0, X, Y, h => by cases h; exact .zero _
  | k + 1, X, Y, h => by
    have h' : Calls (2 + 2 * k) X Y := by simpa [Nat.mul_succ, Nat.add_comm] using h
    obtain ⟨Z, h₁, h₂⟩ := Calls.split h'
    cases h₁ with
    | succ c₁ h₁ => cases h₁ with
      | succ c₂ h₁ => cases h₁ with
        | zero => exact .succ (l_D _ _ _ c₁ c₂) (calls_D k h₂)

/-- The three phases of a digit, `100`, `010`, `110`. -/
def digit : Fin 3 → List Bool
  | 0 => [true, false, false]
  | 1 => [false, true, false]
  | 2 => [true, true, false]

/-- Calls passed on by one call on the digit in phase `i`. -/
def pass1 : Fin 3 → Nat
  | 0 => 1 | 1 => 0 | 2 => 1

/-- Calls passed on by `k` calls on the digit in phase `i`. -/
def pass : Fin 3 → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => pass1 i + pass (i + 1) k

theorem digit_one (i : Fin 3) {X Y : Tape} (h : Calls (pass1 i) X Y) :
    Call (app (digit i) X) (app (digit (i + 1)) Y) := by
  match i, h with
  | 0, h => cases h with
    | succ c h => cases h with
      | zero => exact l_a _ _ c
  | 1, h => cases h with
    | zero => exact l_c _
  | 2, h => cases h with
    | succ c h => cases h with
      | zero => exact l_b _ _ c

/-- The phase after `k` more calls. -/
def adv : Fin 3 → Nat → Fin 3
  | i, 0 => i
  | i, k + 1 => adv (i + 1) k

/-- **The digit**: `k` calls on a digit in phase `i` move it on by `k` phases and pass `pass i k` calls on. -/
theorem calls_digit : ∀ (k : Nat) (i : Fin 3) {X Y : Tape}, Calls (pass i k) X Y →
    Calls k (app (digit i) X) (app (digit (adv i k)) Y)
  | 0, i, X, Y, h => by cases h; exact Calls.zero _
  | k + 1, i, X, Y, h => by
    obtain ⟨Z, h₁, h₂⟩ := Calls.split (m := pass1 i) (n := pass (i + 1) k) h
    exact .succ (digit_one i h₁) (calls_digit k (i + 1) h₂)

/-- Over a full turn a digit is back in its phase and has passed on 2 calls. -/
theorem turn (i : Fin 3) : adv i 3 = i ∧ pass i 3 = 2 := by
  match i with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl⟩

end H3919

#print axioms H3919.calls_D
#print axioms H3919.calls_digit
