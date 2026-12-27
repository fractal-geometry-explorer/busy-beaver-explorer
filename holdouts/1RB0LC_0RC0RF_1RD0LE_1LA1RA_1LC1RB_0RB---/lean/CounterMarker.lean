import FrontierGate

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the marker at the counter

Written by hand on top of the generated rules of `Frontier.lean`.  When the marker `001010` stands in front of the
counter `(0010)^n tail`, one visit turns the block into a bar by a loop that takes five words off and puts seven on
(`loop_run`).  What comes back depends on the number of words left, 0 to 4 (`endForm`): a counter with tail 010011 or
001 or 00011, or a new gate with its flag at 1 and behind it a new counter of one word, or a short end form.
`marker_counter` is the whole visit for each of the seven tails.
-/

namespace H104920

open TM

/-- Inside the loop: `L 1 (0111)^a 0 0 (0111)^k E> 0 0 1`. -/
def loopCfg (a k : Nat) (L : Tape) : Config :=
  ⟨rep k [true, true, true, false] (cons false (cons false (rep a [true, true, true, false] (cons true L)))),
    cons false (cons false (cons true blank)), .E⟩

/-- One lap, for any number of words from five up. -/
theorem lap (a k : Nat) (L : Tape) : ∃ n, steps n (loopCfg (a + 1) (k + 5) L) = some (loopCfg (a + 8) k L) := by
  cases k with
  | zero => exact ⟨_, loop_last a L⟩
  | succ k => exact ⟨_, loop_lap a k L⟩

/-- `q` laps. -/
theorem loop_run : ∀ (q a r : Nat) (L : Tape),
    ∃ n, steps n (loopCfg (a + 1) (5 * q + r) L) = some (loopCfg (a + 7 * q + 1) r L)
  | 0, a, r, L => ⟨0, by rw [show 5 * 0 + r = r by omega]; rfl⟩
  | q + 1, a, r, L => by
    obtain ⟨n1, h1⟩ := lap a (5 * q + r) L
    obtain ⟨n2, h2⟩ := loop_run q (a + 7) r L
    rw [show 5 * (q + 1) + r = 5 * q + r + 5 by omega, show a + 7 * (q + 1) + 1 = a + 7 + 7 * q + 1 by omega]
    exact ⟨n1 + n2, steps_seq trans h1 h2⟩

/-- What the visit leaves when `r` words are left in the loop. -/
def endForm (a : Nat) : Nat → Tape
  | 0 => rep (a + 2) w (app [false, true, false, false, true, true] blank)
  | 1 => rep (a + 4) w (app [false, false, true] blank)
  | 2 => rep (a + 4) w (cons false (cons true (app [false, true, false, false, true, true] blank)))
  | 3 => rep (a + 6) w (app [false, false, false, true, true] blank)
  | _ => rep (a + 6) w (cons false (cons true (app [false, false, true, true, true, true] blank)))

/-- Two re-bracketings of what the loop leaves. -/
theorem end1 (a : Nat) (X : Tape) :
    cons false (app [false, true, false, false] (rep (a + 1) [false, true, false, false]
      (app [false, true, false, false] (app [false, true, false, false] X)))) = rep (a + 4) w (cons false X) := by
  rw [z_rot' a]
  exact rep_app_comm (a + 3) w (cons false X)

theorem end3 (a : Nat) (X : Tape) :
    cons false (app [false, true, false, false] (rep (a + 1) [false, true, false, false]
      (app [false, true, false, false] (app [false, true, false, false] (app [false, true, false, false]
        (app [false, true, false, false] X)))))) = rep (a + 6) w (cons false X) := by
  rw [end1 a]
  exact (rep_app_comm (a + 4) w (app w (cons false X))).trans (rep_app_comm (a + 5) w (cons false X))

/-- The five exits. -/
theorem loop_finish (a r : Nat) (hr : r < 5) :
    ∃ Q, (∀ L, ∃ n, steps n (loopCfg (a + 1) r L) = some ⟨L, cons true (cons true Q), .C⟩) ∧
      cons false Q = endForm a r := by
  match r, hr with
  | 0, _ => exact ⟨_, fun L => ⟨_, loop_out_0 a L⟩, rfl⟩
  | 1, _ => exact ⟨_, fun L => ⟨_, loop_out_1 a L⟩, end1 a (app [false, true] blank)⟩
  | 2, _ => exact ⟨_, fun L => ⟨_, loop_out_2 a L⟩, end1 a (app [true, false, true, false, false, true, true] blank)⟩
  | 3, _ => exact ⟨_, fun L => ⟨_, loop_out_3 a L⟩, end3 a (app [false, false, true, true] blank)⟩
  | 4, _ => exact ⟨_, fun L => ⟨_, loop_out_4 a L⟩, end3 a (app [true, false, false, true, true, true, true] blank)⟩

/-- From an entry of the loop to the end of the visit. -/
theorem marker_from (W : Tape) (a k : Nat)
    (h : ∀ L, ∃ n, steps n ⟨cons true L, W, .B⟩ = some (loopCfg (a + 1) k L)) :
    ∃ Q, Tick W Q ∧ cons false Q = endForm (a + 7 * (k / 5)) (k % 5) := by
  obtain ⟨Q, h2, hQ⟩ := loop_finish (a + 7 * (k / 5)) (k % 5) (Nat.mod_lt _ (by omega))
  refine ⟨Q, fun L => ?_, hQ⟩
  obtain ⟨n1, h1⟩ := h L
  obtain ⟨n3, h3⟩ := loop_run (k / 5) a (k % 5) L
  rw [show 5 * (k / 5) + k % 5 = k from Nat.div_add_mod k 5] at h3
  obtain ⟨n4, h4⟩ := h2 L
  exact ⟨_, steps_seq trans h1 (steps_seq trans h3 h4)⟩

/-- The marker in front of a counter of `n` words with tail `t`. -/
abbrev markedCounter (n : Nat) (t : List Bool) : Tape :=
  app [false, false, true, false, true, false] (rep n w (app t blank))

/-- **The marker at the counter**, for each of the seven tails (`k + 1` words enter the loop). -/
theorem marker_counter (k : Nat) :
    (∃ Q, Tick (markedCounter (k + 6) [false, true, true]) Q ∧
      cons false Q = endForm (7 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) ∧
    (∃ Q, Tick (markedCounter (k + 5) [false, false, true]) Q ∧
      cons false Q = endForm (6 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) ∧
    (∃ Q, Tick (markedCounter (k + 5) [false, false, true, true]) Q ∧
      cons false Q = endForm (5 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) ∧
    (∃ Q, Tick (markedCounter (k + 4) [false, false, false, true, true]) Q ∧
      cons false Q = endForm (4 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) ∧
    (∃ Q, Tick (markedCounter (k + 3) [false, true, false, false, true, true]) Q ∧
      cons false Q = endForm (3 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) ∧
    (∃ Q, Tick (markedCounter (k + 2) [false, false, false, false, true, true]) Q ∧
      cons false Q = endForm (2 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) ∧
    (∃ Q, Tick (markedCounter (k + 1) [false, false, true, true, true, true]) Q ∧
      cons false Q = endForm (1 + 7 * ((k + 1) / 5)) ((k + 1) % 5)) :=
  ⟨marker_from _ 7 (k + 1) fun L => ⟨_, loop_in_0 k L⟩, marker_from _ 6 (k + 1) fun L => ⟨_, loop_in_1 k L⟩,
   marker_from _ 5 (k + 1) fun L => ⟨_, loop_in_2 k L⟩, marker_from _ 4 (k + 1) fun L => ⟨_, loop_in_3 k L⟩,
   marker_from _ 3 (k + 1) fun L => ⟨_, loop_in_4 k L⟩, marker_from _ 2 (k + 1) fun L => ⟨_, loop_in_5 k L⟩,
   marker_from _ 1 (k + 1) fun L => ⟨_, loop_in_6 k L⟩⟩

end H104920
