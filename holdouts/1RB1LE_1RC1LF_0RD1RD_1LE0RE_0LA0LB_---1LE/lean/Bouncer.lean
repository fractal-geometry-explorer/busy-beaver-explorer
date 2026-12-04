import Rules

/-!
# The bouncer of 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE (4 December 2026)

Some right-end visits never come back: the cycle uses up every timer and leaves the tape `0 (110)^(n+1) 1`
with the head in state E on the blank cell at the left end.  `bounce` (in `Rules.lean`, generated) says one round
turns it into `0 (110)^(n+2) 1`.  Here: so the machine never halts from such a tape.  This is what the one-cycle
scans (`py/listscan.py`) report as BOUNCER, for example from the block lists `4 1`, `7 7` and `10 10`.
-/

namespace H99198

open TM

/-- The bouncer tape `0 (110)^(n+1) 1`, head in state E on the blank cell left of it. -/
def bcfg (n : Nat) : Cfg St := ⟨blank, cons false (rep (n + 1) [true, true, false] (cons true blank)), .E⟩

/-- Steps for `k` rounds from `bcfg n`. -/
def btime (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (8 * n + 16) + btime (n + 1) k

theorem bounce_step (n : Nat) : steps (8 * n + 16) (bcfg n) = some (bcfg (n + 1)) := by
  have h := bounce n
  simpa [bcfg] using h

theorem bounce_rounds (k : Nat) : ∀ n, steps (btime n k) (bcfg n) = some (bcfg (n + k)) := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    have h2 := ih (n + 1)
    have e : n + 1 + k = n + (k + 1) := by omega
    rw [e] at h2
    exact TM.steps_seq trans (bounce_step n) h2

theorem btime_ge (k : Nat) : ∀ n, k ≤ btime n k := by
  induction k with
  | zero => intro n; exact Nat.zero_le _
  | succ k ih => intro n; have := ih (n + 1); simp only [btime]; omega

/-- The bouncer never halts. -/
theorem bounce_never_halts (n : Nat) : ¬ TM.Halts trans (bcfg n) := by
  apply TM.not_halts_of_forall
  intro N
  have h := bounce_rounds N n
  have e : btime n N = N + (btime n N - N) := by have := btime_ge N n; omega
  rw [e] at h
  exact TM.steps_le trans h

end H99198
