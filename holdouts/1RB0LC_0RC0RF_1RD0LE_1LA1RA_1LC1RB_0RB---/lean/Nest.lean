import Tick

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the right part of the tape answers ticks forever

Written by hand on top of the generated rules of `Tick.lean`.

In every round the head visits the right part of the tape once.  It enters in state B with a 1 behind it and comes
back in state C leaving two 1s; the right part of the next round is `0 R`.  `Tick W R` says exactly that, for every
tape on the left, so a tick can be used anywhere.

* `Counter`: the block `(0010)^k` with one of its seven tails, then blank tape.
* `Gate S`: a block `(0010)^n`, a 0, a flag cell, and behind it a right part from `S`.  With the flag at 1 a tick
  clears the flag and touches nothing else; with the flag at 0 the tick is handed to the part behind, and the flag
  is set on the way back.  So the part behind a gate gets every second tick.
* `Nest d`: `d` gates around a counter.

`nest_ticker`: every `Nest d` answers a tick with another member of `Nest d`.
`bar_run`: with such a right part, a bar of `b + 2 * j` words is carried `2 * j` words to the left in `j` rounds,
whatever is further left.

Not covered here: what happens when the bar is used up (a block of the right part then becomes a new bar), so this
is a statement about the long quiet stretches of the run, not a proof that the machine never halts.
-/

namespace H104920

open TM

/-- The word of the blocks on the right. -/
abbrev w : List Bool := [false, false, true, false]

/-- One visit of the head to the right part `W`: in at B with a 1 behind it, out at C leaving `1 1 R`. -/
def Tick (W R : Tape) : Prop :=
  ∀ L : Tape, ∃ n, steps n ⟨cons true L, W, .B⟩ = some ⟨L, cons true (cons true R), .C⟩

/-- A set of right parts that answers every tick with one of its own, and whose members start with `0 0`. -/
structure Ticker (S : Tape → Prop) : Prop where
  tick : ∀ W, S W → ∃ R, Tick W R ∧ S (cons false R)
  zz : ∀ W, S W → ∃ X, W = cons false (cons false X)

/-- The counter: a block of at least one word, then one of the seven tails, then blank tape. -/
inductive Counter : Tape → Prop
  | t011 (k : Nat) : Counter (rep (k + 1) w (app [false, true, true] blank))
  | t001 (k : Nat) : Counter (rep (k + 1) w (app [false, false, true] blank))
  | t0011 (k : Nat) : Counter (rep (k + 1) w (app [false, false, true, true] blank))
  | t00011 (k : Nat) : Counter (rep (k + 1) w (app [false, false, false, true, true] blank))
  | t010011 (k : Nat) : Counter (rep (k + 1) w (app [false, true, false, false, true, true] blank))
  | t000011 (k : Nat) : Counter (rep (k + 1) w (app [false, false, false, false, true, true] blank))
  | t001111 (k : Nat) : Counter (rep (k + 1) w (app [false, false, true, true, true, true] blank))

/-- `0 0 (1000)^n X = (0010)^n 0 0 X`. -/
theorem zz_rot (n : Nat) (X : Tape) :
    cons false (cons false (rep n [true, false, false, false] X)) = rep n w (cons false (cons false X)) :=
  rep_rotate n [false, false] [true, false, false, false] w rfl X

theorem counter_ticker : Ticker Counter where
  zz := by
    intro W h
    cases h <;> exact ⟨_, rfl⟩
  tick := by
    intro W h
    cases h with
    | t011 k =>
      refine ⟨_, fun L => ⟨_, tick_0 k L⟩, ?_⟩
      have e := zz_rot (k + 1) (cons true blank)
      exact e ▸ Counter.t001 k
    | t001 k => exact ⟨_, fun L => ⟨_, tick_1 k L⟩, Counter.t0011 (k + 1)⟩
    | t0011 k =>
      refine ⟨_, fun L => ⟨_, tick_2 k L⟩, ?_⟩
      have e := zz_rot (k + 1) (cons false (cons true (cons true blank)))
      exact e ▸ Counter.t00011 k
    | t00011 k => exact ⟨_, fun L => ⟨_, tick_3 k L⟩, Counter.t010011 k⟩
    | t010011 k =>
      refine ⟨_, fun L => ⟨_, tick_4 k L⟩, ?_⟩
      have e := zz_rot (k + 1) (cons false (cons false (cons true (cons true blank))))
      exact e ▸ Counter.t000011 k
    | t000011 k => exact ⟨_, fun L => ⟨_, tick_5 k L⟩, Counter.t001111 k⟩
    | t001111 k =>
      refine ⟨_, fun L => ⟨_, tick_6 k L⟩, ?_⟩
      have e := zz_rot (k + 1) (cons true (cons false (cons false (cons true (cons true blank)))))
      have e2 := rep_app_comm (k + 1) w (app [false, true, true] blank)
      exact e ▸ e2 ▸ Counter.t011 (k + 1)

/-- A gate in front of a right part from `S`: block, 0, flag, rest. -/
inductive Gate (S : Tape → Prop) : Tape → Prop
  | one (n : Nat) (R : Tape) : S (cons false R) → Gate S (rep (n + 1) w (cons false (cons true R)))
  | zero (n : Nat) (R : Tape) : S (cons false (cons false R)) →
      Gate S (rep (n + 1) w (cons false (cons false (cons false R))))

/-- `1 1 0 (1110)^n 1 L = (1101)^(n+1) L`, the block as the head leaves it behind on the left. -/
theorem left_rot (n : Nat) (L : Tape) :
    cons true (cons true (cons false (rep n [true, true, true, false] (cons true L)))) =
      rep (n + 1) [true, true, false, true] L := by
  have e := rep_rotate n [true, true, false] [true, true, true, false] [true, true, false, true] rfl (cons true L)
  have e2 := rep_app_comm n [true, true, false, true] L
  exact e.trans e2

theorem gate_ticker {S : Tape → Prop} (hS : Ticker S) : Ticker (Gate S) where
  zz := by
    intro W h
    cases h <;> exact ⟨_, rfl⟩
  tick := by
    intro W h
    cases h with
    | one n R hR =>
      refine ⟨_, fun L => ⟨_, gate_flag1 n L R⟩, ?_⟩
      obtain ⟨X, hX⟩ := hS.zz _ hR
      have hR' : R = cons false X := congrArg tail hX
      subst hR'
      have e := zz_rot (n + 1) (cons false X)
      exact e ▸ Gate.zero n X hR
    | zero n R hR =>
      obtain ⟨R2, hT, hR2⟩ := hS.tick _ hR
      refine ⟨cons false (cons true (cons false (rep n w (cons false (cons true R2))))), fun L => ?_, Gate.one n R2 hR2⟩
      obtain ⟨m, hm⟩ := hT (cons false (cons true (cons true (cons false (rep n [true, true, true, false] (cons true L))))))
      have h1 := gate_in n L R
      have h3 := gate_out n L R2
      rw [← left_rot n L] at h3
      exact ⟨_, steps_seq trans h1 (steps_seq trans hm h3)⟩

/-- `d` gates around a counter. -/
def Nest : Nat → Tape → Prop
  | 0 => Counter
  | d + 1 => Gate (Nest d)

theorem nest_ticker : ∀ d, Ticker (Nest d)
  | 0 => counter_ticker
  | d + 1 => gate_ticker (nest_ticker d)

/-- The tape as the head comes back from the right: `L (1110)^a 0 (0111)^b 0110 1011 C> 1 1 R`. -/
def barCfg (a b : Nat) (L R : Tape) : Config :=
  ⟨app [true, true, false, true, false, true, true, false]
      (rep b [true, true, true, false] (cons false (rep a [false, true, true, true] L))),
    cons true (cons true R), .C⟩

/-- One round: the bar's half (`bar_pass`) and then a tick of the right part. -/
theorem bar_round (a b : Nat) (L R R2 : Tape) (hT : Tick (cons false R) R2) :
    ∃ n, steps n (barCfg a (b + 2) L R) = some (barCfg (a + 2) b L R2) := by
  have h1 := bar_pass b (rep a [false, true, true, true] L) R
  obtain ⟨m, hm⟩ := hT (app [true, true, false, true, false, true, true, false] (rep b [true, true, true, false]
    (app [false, false, true, true, true, false, true, true, true] (rep a [false, true, true, true] L))))
  have e : a + 2 = 2 + a := by omega
  refine ⟨32 * b + 113 + m, ?_⟩
  have h := steps_seq trans h1 hm
  unfold barCfg
  rw [e, rep_add 2 a]
  exact h

/-- `j` rounds: with a right part from a ticker, the bar goes `2 * j` words to the left, for any tape `L`
further left, and the right part stays in the set. -/
theorem bar_run {S : Tape → Prop} (hS : Ticker S) : ∀ (j a b : Nat) (L R : Tape), S (cons false R) →
    ∃ n R', steps n (barCfg a (b + 2 * j) L R) = some (barCfg (a + 2 * j) b L R') ∧ S (cons false R')
  | 0, a, b, L, R, hR => ⟨0, R, rfl, hR⟩
  | j + 1, a, b, L, R, hR => by
    obtain ⟨R2, hT, hR2⟩ := hS.tick _ hR
    have eb : b + 2 * (j + 1) = (b + 2 * j) + 2 := by omega
    have ea : a + 2 * (j + 1) = (a + 2) + 2 * j := by omega
    obtain ⟨n1, h1⟩ := bar_round a (b + 2 * j) L R R2 hT
    obtain ⟨n2, R', h2, hR'⟩ := bar_run hS j (a + 2) b L R2 hR2
    rw [eb, ea]
    exact ⟨_, R', steps_seq trans h1 h2, hR'⟩

end H104920
