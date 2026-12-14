import Clock

/-!
# The letters of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE (the call view of busycoq PR 48)

A *B-call* `BCall R R' e` enters a right tape `R` in state B (head on its first cell) and comes back, `e` steps
later, in state E one cell to the left, leaving `R'`:

    L b B> R   reaches   L E> b R'      for every `L` and every cell `b`.

`BChain m R R' E`: `m` B-calls in a row, of total cost `E`.

The words of this machine are, apart from a short end, sequences of *letters*
`Dl i x = 1 x 1^(2i+1) 0` (letter size `j = i + 1`, phase `x`).  A B-call into a letter does one of two things:

* `letter_true`  : phase 1 absorbs the call: `Dl i true R` becomes `Dl i false R` in 3 steps, no call goes on.
* `letter_false` : phase 0 passes `2^i` B-calls to the rest and becomes phase 1:
  `Dl i false R` becomes `Dl i true R'` whenever `2^i` B-calls take `R` to `R'` (cost `E`), in exactly
  `E + 11·2^i − 1` steps.

So each letter is a binary digit that passes `2^(j−1)` calls for every two it receives (a gear of `SOC_Long49b.v`),
and a word of letters is a mixed-radix counter that the clock counts down.  For `i ≥ 1` the letter is the clock
itself: after three steps its call is the sweep of `tick (i − 1)` (`Clock.lean`), so the law follows from `tick`.
`pstep_of_bcalls`: one P-step of the clock is two B-calls (with 10 steps of its own).
-/

namespace H131953

open TM

/-- One B-call into `R`: `L b B> R` reaches `L E> b R'` in `e` steps, for every `L` and `b`. -/
def BCall (R R' : Tape) (e : Nat) : Prop :=
  ∀ (L : Tape) (b : Bool), steps e ⟨cons b L, R, .B⟩ = some ⟨L, cons b R', .E⟩

/-- `m` B-calls in a row, of total cost `E`. -/
inductive BChain : Nat → Tape → Tape → Nat → Prop
  | zero (R : Tape) : BChain 0 R R 0
  | succ {m : Nat} {R R1 R2 : Tape} {e E : Nat} : BCall R R1 e → BChain m R1 R2 E → BChain (m + 1) R R2 (e + E)

theorem BChain.split : ∀ (x y : Nat) {R R2 : Tape} {E : Nat}, BChain (x + y) R R2 E →
    ∃ R1 E1 E2, BChain x R R1 E1 ∧ BChain y R1 R2 E2 ∧ E = E1 + E2 := by
  intro x
  induction x with
  | zero => intro y R R2 E h; exact ⟨R, 0, E, .zero R, by simpa using h, by omega⟩
  | succ x ih =>
    intro y R R2 E h
    rw [show x + 1 + y = (x + y) + 1 by omega] at h
    cases h with
    | succ hs hc =>
      obtain ⟨R1, E1, E2, h1, h2, he⟩ := ih y hc
      exact ⟨R1, _ + E1, E2, .succ hs h1, h2, by omega⟩

/-- A P-step of the clock is two B-calls: `L 0 0 0 1 B> W` reaches `L F> 1 1 1 0 W2`. -/
theorem pstep_of_bcalls {W W1 W2 : Tape} {e1 e2 : Nat} (h1 : BCall W W1 e1) (h2 : BCall W1 W2 e2) :
    PStep W W2 (e1 + e2 + 10) := by
  intro L
  have s1 := h1 (cons false (cons false (cons false L))) true
  have s2 : steps 7 ⟨cons false (cons false (cons false L)), cons true W1, .E⟩ =
      some ⟨cons true (cons false (cons false (cons true L))), W1, .B⟩ := rfl
  have s3 := h2 (cons false (cons false (cons true L))) true
  have s4 : steps 3 ⟨cons false (cons false (cons true L)), cons true W2, .E⟩ = some ⟨L, J 0 W2, .F⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans s1 (steps_seq trans s2 (steps_seq trans s3 s4)))

/-- `2m` B-calls make `m` P-steps. -/
theorem pchain_of_bchain : ∀ (m : Nat) {R R' : Tape} {E : Nat}, BChain (2 * m) R R' E → PChain m R R' (E + 10 * m) := by
  intro m
  induction m with
  | zero => intro R R' E h; cases h; exact .zero R
  | succ m ih =>
    intro R R' E h
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] at h
    cases h with
    | @succ _ _ _ _ e1 E1 hs hc =>
      cases hc with
      | @succ _ _ _ _ e2 E2 hs2 hc2 =>
        have := PChain.succ (pstep_of_bcalls hs hs2) (ih hc2)
        have he : e1 + e2 + 10 + (E2 + 10 * m) = e1 + (e2 + E2) + 10 * (m + 1) := by omega
        rw [he] at this
        exact this

/-- The letter `1 x 1^(2i+1) 0` (size `j = i + 1`, phase `x`) in front of `R`. -/
def Dl (i : Nat) (x : Bool) (R : Tape) : Tape := cons true (cons x (rep (2 * i + 1) [true] (cons false R)))

/-- Phase 1 absorbs a B-call. -/
theorem letter_true (i : Nat) (R : Tape) : BCall (Dl i true R) (Dl i false R) 3 := by
  intro L b
  rfl

theorem rep_false_split (n : Nat) (X : Tape) :
    rep (2 * n + 4) [false] X = cons false (cons false (rep (2 * n) [false] (cons false (cons false X)))) := by
  rw [show 2 * n + 4 = 2 + (2 * n + 2) by omega, rep_add, rep_add]
  rfl

/-- The A-sweep over the letter's ones (`A1 = 0RA`). -/
theorem sweep_A (k : Nat) (L R : Tape) :
    steps k ⟨L, rep k [true] R, .A⟩ = some ⟨rep k [false] L, R, .A⟩ := by
  have c1 : ∀ L R : Tape, steps 1 ⟨app [] L, app [true] R, .A⟩ = some ⟨app [] (app [false] L), R, .A⟩ :=
    fun _ _ => rfl
  have := cross_r trans c1 k L R
  simpa using this

/-- The clock block `J (i+1)` is the letter `Dl (i+1)` in phase 1. -/
theorem J_eq_Dl (i : Nat) (R : Tape) : J (i + 1) R = Dl (i + 1) true R := by
  unfold J Dl
  have h1 : cons true (cons true (cons false R)) = app [true] (app [true] (cons false R)) := rfl
  rw [h1, rep_app_comm, rep_app_comm]
  show app [true] (rep (2 * (i + 1) + 1 + 1) [true] (cons false R)) = _
  rfl

/-- Phase 0 passes `2^i` B-calls and becomes phase 1. -/
theorem letter_false (i : Nat) {R R' : Tape} {E : Nat} (h : BChain (2 ^ i) R R' E) :
    BCall (Dl i false R) (Dl i true R') (E + 11 * 2 ^ i - 1) := by
  intro L b
  cases i with
  | zero =>
    -- `1 0 1 0`: one call, 6 steps before it and 4 after
    cases h with
    | succ hs hz =>
      cases hz
      have s1 : steps 6 ⟨cons b L, Dl 0 false R, .B⟩ =
          some ⟨cons true (cons false (cons false (cons true (cons b L)))), R, .B⟩ := rfl
      have s2 := hs (cons false (cons false (cons true (cons b L)))) true
      have s3 : steps 4 ⟨cons false (cons false (cons true (cons b L))), cons true R', .E⟩ =
          some ⟨L, cons b (Dl 0 true R'), .E⟩ := rfl
      exact steps_congr trans (by simp; omega) (steps_seq trans s1 (steps_seq trans s2 s3))
  | succ n =>
    -- after 3 steps and the A-sweep, the call is at the end of the sweep of `tick n`
    have s1 : steps 3 ⟨cons b L, Dl (n + 1) false R, .B⟩ =
        some ⟨cons true (cons b L), rep (2 * n + 4) [true] (cons false R), .A⟩ := by
      show steps 3 ⟨cons b L, cons true (cons false (rep (2 * n + 3) [true] (cons false R))), .B⟩ = _
      rfl
    have s2 := sweep_A (2 * n + 4) (cons true (cons b L)) (cons false R)
    rw [rep_false_split] at s2
    have s3 : steps 1 ⟨cons false (cons false (rep (2 * n) [false] (cons false (cons false (cons true (cons b L)))))),
        cons false R, .A⟩ = some ⟨cons true (cons false (cons false (rep (2 * n) [false]
          (cons false (cons false (cons true (cons b L))))))), R, .B⟩ := rfl
    -- the tick from `L b 0 0 F> J n R`
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by rw [Nat.pow_succ]; omega] at h
    have hp := pchain_of_bchain (2 ^ n) h
    have ht := tick n R R' (E + 10 * 2 ^ n) hp (cons b L)
    have hs := rule_sweep n (cons b L) R
    have p1 : 2 * n + 8 ≤ 12 * 2 ^ n - 2 := by
      have := Nat.lt_two_pow_self (n := n)
      omega
    have ht' : steps ((2 * n + 8) + (E + 10 * 2 ^ n + 12 * 2 ^ n - 2 - (2 * n + 8)))
        ⟨cons false (cons false (cons b L)), J n R, .F⟩ = some ⟨cons b L, J (n + 1) R', .F⟩ :=
      steps_congr trans (by omega) ht
    have rest := steps_add_split trans _ _ hs ht'
    -- `F1 = 1LE`: the call returns
    have s4 : steps 1 ⟨cons b L, J (n + 1) R', .F⟩ = some ⟨L, cons b (Dl (n + 1) true R'), .E⟩ := by
      rw [← J_eq_Dl]
      rfl
    have := steps_seq trans s1 (steps_seq trans s2 (steps_seq trans s3 (steps_seq trans rest s4)))
    refine steps_congr trans ?_ this
    have := Nat.lt_two_pow_self (n := n)
    rw [Nat.pow_succ]
    omega

end H131953
