import Gears

/-!
# The digit zone is a counter that never halts

`Chain X`: `X` is a row of digits (`100`, `010`, `110`, any phases) followed by blank tape. Any number of calls on
such a tape returns, and leaves again a row of digits followed by blank tape (`chain_calls`): blank cells take a call
by becoming the digit `100`, digits are gears passing on at most as many calls as they get. So the right part of every
round word, which is such a row (`py/counter.py`), can never make the machine halt.
-/

namespace H3919

open TM

inductive Chain : Tape → Prop
  | blank : Chain blank
  | digit (i : Fin 3) {X : Tape} : Chain X → Chain (app (digit i) X)

theorem pass1_le (i : Fin 3) : pass1 i ≤ 1 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide

theorem pass_le : ∀ (i : Fin 3) (k : Nat), pass i k ≤ k
  | _, 0 => Nat.le_refl 0
  | i, k + 1 => by
    have h1 := pass1_le i
    have h2 := pass_le (i + 1) k
    show pass1 i + pass (i + 1) k ≤ k + 1
    omega

/-- A blank cell takes a call by becoming the digit `100`. -/
theorem blank_call : Call blank (app (digit 0) blank) := by
  have h := l_Z blank
  have e1 : app [false] blank = blank := (blank_eq).symm
  have e2 : app [true] blank = app (digit 0) blank := by
    show cons true blank = cons true (cons false (cons false blank))
    rw [← blank_eq, ← blank_eq]
  rw [e1, e2] at h
  exact h

/-- Any number of calls on blank tape: a row of digits followed by blank tape. -/
theorem blank_calls : ∀ (n m : Nat), m ≤ n → ∃ Y, Chain Y ∧ Calls m blank Y
  | _, 0, _ => ⟨blank, .blank, .zero _⟩
  | n + 1, m + 1, h => by
    obtain ⟨Y, hY, hc⟩ := blank_calls n (pass 0 m) (by have := pass_le 0 m; omega)
    exact ⟨_, .digit _ hY, .succ blank_call (calls_digit m 0 hc)⟩

/-- **The counter never halts**: any number of calls on a row of digits followed by blank tape returns, and leaves
such a row again. -/
theorem chain_calls {X : Tape} (hX : Chain X) : ∀ k, ∃ Y, Chain Y ∧ Calls k X Y := by
  induction hX with
  | blank => exact fun k => blank_calls k k (Nat.le_refl k)
  | digit i _ ih =>
    intro k
    obtain ⟨Y, hY, hc⟩ := ih (pass i k)
    exact ⟨_, .digit _ hY, calls_digit k i hc⟩

end H3919

#print axioms H3919.chain_calls
