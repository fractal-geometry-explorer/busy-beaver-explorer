import BadMeetings
import RightEnd

/-!
# What a bad meeting does to the distances between walls

A wall without a bad meeting takes two tokens at each visit, leaves two behind and lets the visit through, so the distances to the walls in front and behind do not change.
A bad meeting holds visits back.  The wall leaves as many tokens behind as it takes, so it closes the two distances together by exactly the visits
that it holds back, two tokens for each (`table_cost`, for the 40 bad meetings of `BadMeetings.lean`).  There is no bound that holds for every row of tokens:
in front of `3 n + 2` empty tokens a wall holds back `n + 1` visits (`empty_stretch`).
-/

namespace H124153

open TM

/-- `3 n + 2` empty tokens and a token `w`. -/
def stretch (w : Nat) : Nat → List Nat
  | 0 => [0, 0, w]
  | n + 1 => 0 :: 0 :: 0 :: stretch w n

/-- What the wall leaves behind there. -/
def crossed : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: 0 :: 0 :: crossed n

/-- **A stretch of empty tokens.**  In `2 (n + 1)` visits the rest has only `n + 1`. -/
theorem empty_stretch (w : Nat) {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) : ∀ n i : Nat,
    Nexts (2 * (n + 1)) (ahead 0 (app (tT (stretch w n)) (X i))) (app (tT (crossed (n + 1))) (ahead w (X (i + (n + 1)))))
  | 0, i => crash w (hX i)
  | n + 1, i => by
    have h := (crash 0 (next_tokens (stretch w n) (hX i))).trans (nexts_tokens [1, 0, 0] (empty_stretch w hX n (i + 1)))
    have e : 2 + 2 * (n + 1) = 2 * (n + 1 + 1) := by omega
    have e' : i + 1 + (n + 1) = i + (n + 1 + 1) := by omega
    rw [e, e'] at h
    exact h

/-- The bad meetings of the table: as many tokens left as taken, and one to four visits held back. -/
theorem table_cost : ∀ e ∈ table, e.1.length = e.2.2.2.1.length + e.2.2.2.2.2.length ∧ e.2.2.1 < e.2.1 ∧ e.2.1 ≤ e.2.2.1 + 4 := by decide +kernel

#print axioms empty_stretch
#print axioms table_cost

end H124153
