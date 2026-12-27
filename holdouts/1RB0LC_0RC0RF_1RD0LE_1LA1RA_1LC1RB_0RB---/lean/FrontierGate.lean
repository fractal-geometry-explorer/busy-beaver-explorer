import Nest
import Frontier

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the waiting frontier behind a gate, as ticks

Written by hand on top of the generated rules of `Frontier.lean`.  Behind a gate with its flag at 0 the frontier waits
in three phases, `00 X`, `011010 X`, `001110 X` (decode/NOTES.md, "The frontier").  The first two answer a visit
without passing it on.  The third passes one tick to `0010 X` and, if that part still starts with a word afterwards,
leaves the marker `001010` in front of the rest.  Together: three ticks of the gate cost X one tick.
-/

namespace H104920

open TM

/-- A gate of `n + 1` words with flag 0 in front of a right part `0 Y`. -/
abbrev gate0 (n : Nat) (Y : Tape) : Tape := rep (n + 1) w (cons false (cons false Y))

/-- First waiting phase to second: X loses its first word. -/
theorem wait0_tick (n : Nat) (X : Tape) :
    ∃ R, Tick (gate0 n (app [false] (app w X))) R ∧
      cons false R = gate0 n (app [true, true, false, true, false] X) :=
  ⟨_, fun L => ⟨_, wait_0 n L X⟩, rfl⟩

/-- Second waiting phase to third. -/
theorem wait1_tick (n : Nat) (X : Tape) :
    ∃ R, Tick (gate0 n (app [true, true, false, true, false] X)) R ∧
      cons false R = gate0 n (app [false, true, true, true, false] X) :=
  ⟨_, fun L => ⟨_, wait_1 n L X⟩, zz_rot (n + 1) _⟩

/-- Third waiting phase to the marker: one tick of `0010 X`, whose result starts with a word again. -/
theorem wait2_tick (n : Nat) (X Y : Tape) (hT : Tick (app w (cons false (cons false X))) (app [false, true, false] Y)) :
    ∃ R, Tick (gate0 n (app [false, true, true, true, false, false, false] X)) R ∧
      cons false R = rep (n + 1) w (cons false (cons true (app [false, true, false, true, false] Y))) := by
  refine ⟨_, fun L => ?_, rfl⟩
  obtain ⟨m, hm⟩ := hT (cons false (cons true (cons false (rep (n + 1) [true, true, false, true] L))))
  have h1 := wait_2_in n L X
  have h3 := wait_2_out n L (app [false, true, false] Y)
  rw [← left_rot n L] at hm h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans hm h3)⟩

/-- `Ticks t W W'`: after `t` visits the right part `W` has become `W'`. -/
inductive Ticks : Nat → Tape → Tape → Prop
  | zero (W : Tape) : Ticks 0 W W
  | succ {t : Nat} {W R W' : Tape} : Tick W R → Ticks t (cons false R) W' → Ticks (t + 1) W W'

theorem Ticks.snoc {t : Nat} {W R R' : Tape} (h : Ticks t W (cons false R)) (h1 : Tick (cons false R) R') :
    Ticks (t + 1) W (cons false R') := by
  generalize e : cons false R = V at h
  induction h with
  | zero W => subst e; exact .succ h1 (.zero _)
  | succ hT _ ih => exact .succ hT (ih e)

/-- `j` rounds of the bar are `j` ticks of the right part, whatever that part is. -/
theorem bar_ticks : ∀ (j a b : Nat) (L R R' : Tape), Ticks j (cons false R) (cons false R') →
    ∃ n, steps n (barCfg a (b + 2 * j) L R) = some (barCfg (a + 2 * j) b L R')
  | 0, a, b, L, R, R', h => by
    generalize e : cons false R = V at h
    generalize e' : cons false R' = V' at h
    cases h
    have : R = R' := congrArg tail (e.trans e'.symm)
    subst this
    exact ⟨0, rfl⟩
  | j + 1, a, b, L, R, R', h => by
    cases h with
    | succ hT h2 =>
      obtain ⟨n1, h1⟩ := bar_round a (b + 2 * j) L R _ hT
      obtain ⟨n2, h3⟩ := bar_ticks j (a + 2) b L _ R' h2
      have ea : a + 2 * (j + 1) = (a + 2) + 2 * j := by omega
      exact ⟨n1 + n2, by rw [ea]; exact steps_seq trans h1 h3⟩

/-- Visits to a part that starts with `0 0` each time (what a gate in front of it needs). -/
inductive TicksZ : Nat → Tape → Tape → Prop
  | zero (W : Tape) : TicksZ 0 W W
  | succ {t : Nat} {X R W' : Tape} : Tick (cons false (cons false X)) R → TicksZ t (cons false R) W' →
      TicksZ (t + 1) (cons false (cons false X)) W'

theorem TicksZ.eq0 {W V : Tape} (h : TicksZ 0 W V) : W = V := by cases h; rfl

theorem TicksZ.eqS {t : Nat} {W V : Tape} (h : TicksZ (t + 1) W V) :
    ∃ X R, W = cons false (cons false X) ∧ Tick (cons false (cons false X)) R ∧ TicksZ t (cons false R) V := by
  cases h with
  | succ hT h2 => exact ⟨_, _, rfl, hT, h2⟩

/-- `0 (0100)^k X = (0010)^k 0 X`. -/
theorem z_rot (n : Nat) (X : Tape) :
    cons false (rep n [false, true, false, false] X) = rep n w (cons false X) :=
  rep_rotate n [false] [false, true, false, false] w rfl X

/-- The same with one word written on each side of the block. -/
theorem z_rot' (a : Nat) (X : Tape) :
    cons false (app [false, true, false, false] (rep (a + 1) [false, true, false, false]
      (app [false, true, false, false] X))) = rep (a + 3) w (cons false X) := by
  rw [rep_app_comm, ← rep_succ, z_rot]

/-- The marker in front of a block of `n` words, a 0, the flag `f`, and the part `0010 00 Z` behind it. -/
abbrev marked (n : Nat) (f : Bool) (Z : Tape) : Tape :=
  app [false, false, true, false, true, false]
    (rep n w (cons false (cons f (app [false, true, false, false, false] Z))))

/-- The head at the bar's right end, about to enter the right part. -/
def enterCfg (a b : Nat) (L W : Tape) : Config :=
  ⟨cons true (app [true, true, false, true, false, true, true, false]
      (rep b [true, true, true, false] (cons false (rep a [false, true, true, true] L)))), W, .B⟩

/-- First tick, then `j` rounds. -/
theorem enter_ticks (j a b : Nat) (L W R : Tape) (h : Ticks (j + 1) W (cons false R)) :
    ∃ n, steps n (enterCfg a (b + 2 * j) L W) = some (barCfg (a + 2 * j) b L R) := by
  cases h with
  | succ hT h2 =>
    obtain ⟨n1, h1⟩ := hT (app [true, true, false, true, false, true, true, false]
      (rep (b + 2 * j) [true, true, true, false] (cons false (rep a [false, true, true, true] L))))
    obtain ⟨n2, h3⟩ := bar_ticks j a b L _ R h2
    exact ⟨n1 + n2, steps_seq trans h1 h3⟩

/-- The last tick can be split off. -/
theorem Ticks.last {t : Nat} {W V : Tape} (h : Ticks (t + 1) W V) :
    ∃ U R, Ticks t W U ∧ Tick U R ∧ V = cons false R := by
  induction t generalizing W with
  | zero => cases h with
    | succ hT h2 => cases h2; exact ⟨_, _, .zero _, hT, rfl⟩
  | succ t ih => cases h with
    | succ hT h2 =>
      obtain ⟨U, R, h3, h4, h5⟩ := ih h2
      exact ⟨U, R, .succ hT h3, h4, h5⟩

/-- The bar used up with no word left: the gate comes back with flag 0, the frontier waits behind it. -/
theorem finish_even (a : Nat) (R : Tape) :
    ∃ Q, (∀ L, ∃ n, steps n (barCfg (a + 1) 0 (cons false (cons true L)) R) = some ⟨L, cons true (cons true Q), .C⟩) ∧
      cons false Q = gate0 (a + 2) (app [false] (cons false R)) :=
  ⟨_, fun L => ⟨_, mark_out_even a L R⟩, z_rot' a (cons false (cons false (cons false R)))⟩

/-- One word left of the bar: one more tick, and the gate comes back with flag 1 and the marker behind it. -/
theorem finish_odd (a : Nat) (R R2 : Tape) (hT : Tick (cons false R) R2) :
    ∃ Q, (∀ L, ∃ n, steps n (barCfg (a + 1) 1 (cons false (cons true L)) R) = some ⟨L, cons true (cons true Q), .C⟩) ∧
      cons false Q = rep (a + 3) w (cons false (cons true (app [false, true, false, true, false] (cons false R2)))) := by
  refine ⟨_, fun L => ?_, z_rot' a (cons true (cons false (cons true (cons false (cons true (cons false (cons false R2)))))))⟩
  obtain ⟨m, hm⟩ := hT (app [true, true, false, true, false, true, false, true, true, false, true, true, true]
    (rep (a + 1) [false, true, true, true] (cons false (cons true L))))
  exact ⟨_, steps_seq trans (mark_turn_odd a L R) (steps_seq trans hm (mark_out_odd a L R2))⟩

/-- **The marker over a gate, waiting case** (length + flag odd).  The part behind loses its first word and gets
`j + 1` ticks, the gate gains two words and has flag 0, and the frontier waits behind it as `00`.
Here for flag 1 and `2 j + 2` words. -/
theorem marker_wait_1 (j : Nat) (Z R : Tape) (h : Ticks (j + 1) (cons false (cons false Z)) (cons false R)) :
    ∃ Q, Tick (marked (2 * j + 2) true Z) Q ∧
      cons false Q = gate0 (2 * j + 3) (app [false] (cons false R)) := by
  obtain ⟨Q, hF, hQ⟩ := finish_even (2 * j + 1) R
  refine ⟨Q, fun L => ?_, hQ⟩
  have h1 := mark_in_1 (2 * j) L Z
  obtain ⟨n2, h2⟩ := enter_ticks j 2 0 (cons false (cons true L)) _ R h
  rw [show 0 + 2 * j = 2 * j by omega, show 2 + 2 * j = (2 * j + 1) + 1 by omega] at h2
  obtain ⟨n3, h3⟩ := hF L
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- The waiting case for flag 0 and `2 j + 3` words: `j + 2` ticks. -/
theorem marker_wait_0 (j : Nat) (Z R : Tape) (h : Ticks (j + 2) (cons false (cons false Z)) (cons false R)) :
    ∃ Q, Tick (marked (2 * j + 3) false Z) Q ∧
      cons false Q = gate0 (2 * j + 4) (app [false] (cons false R)) := by
  obtain ⟨Q, hF, hQ⟩ := finish_even (2 * j + 2) R
  refine ⟨Q, fun L => ?_, hQ⟩
  have h1 := mark_in_0 (2 * j + 1) L Z
  obtain ⟨n2, h2⟩ := enter_ticks (j + 1) 1 0 (cons false (cons true L)) _ R h
  rw [show 0 + 2 * (j + 1) = 2 * j + 1 + 1 by omega, show 1 + 2 * (j + 1) = (2 * j + 2) + 1 by omega] at h2
  obtain ⟨n3, h3⟩ := hF L
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **The marker over a gate, passing case** (length + flag even).  The gate gains one word and has flag 1, and the
marker stands behind it, in front of the ticked part.  Here for flag 0 and `2 j + 2` words: `j + 2` ticks. -/
theorem marker_pass_0 (j : Nat) (Z R : Tape) (h : Ticks (j + 2) (cons false (cons false Z)) (cons false R)) :
    ∃ Q, Tick (marked (2 * j + 2) false Z) Q ∧
      cons false Q = rep (2 * j + 3) w (cons false (cons true (app [false, true, false, true, false] (cons false R)))) := by
  obtain ⟨U, R2, h4, hT, e⟩ := h.last
  obtain rfl : R = R2 := congrArg tail e
  obtain ⟨V, hV⟩ : ∃ V, U = cons false V := by
    obtain ⟨_, V, _, _, e⟩ := h4.last
    exact ⟨V, e⟩
  subst hV
  obtain ⟨Q, hF, hQ⟩ := finish_odd (2 * j) V R hT
  refine ⟨Q, fun L => ?_, hQ⟩
  have h1 := mark_in_0 (2 * j) L Z
  obtain ⟨n2, h2⟩ := enter_ticks j 1 1 (cons false (cons true L)) _ V h4
  rw [show 1 + 2 * j = 2 * j + 1 by omega] at h2
  obtain ⟨n3, h3⟩ := hF L
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- The passing case for flag 1 and `2 j + 3` words: `j + 2` ticks. -/
theorem marker_pass_1 (j : Nat) (Z R : Tape) (h : Ticks (j + 2) (cons false (cons false Z)) (cons false R)) :
    ∃ Q, Tick (marked (2 * j + 3) true Z) Q ∧
      cons false Q = rep (2 * j + 4) w (cons false (cons true (app [false, true, false, true, false] (cons false R)))) := by
  obtain ⟨U, R2, h4, hT, e⟩ := h.last
  obtain rfl : R = R2 := congrArg tail e
  obtain ⟨V, hV⟩ : ∃ V, U = cons false V := by
    obtain ⟨_, V, _, _, e⟩ := h4.last
    exact ⟨V, e⟩
  subst hV
  obtain ⟨Q, hF, hQ⟩ := finish_odd (2 * j + 1) V R hT
  refine ⟨Q, fun L => ?_, hQ⟩
  have h1 := mark_in_1 (2 * j + 1) L Z
  obtain ⟨n2, h2⟩ := enter_ticks j 2 1 (cons false (cons true L)) _ V h4
  rw [show 1 + 2 * j = 2 * j + 1 by omega, show 2 + 2 * j = (2 * j + 1) + 1 by omega] at h2
  obtain ⟨n3, h3⟩ := hF L
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

end H104920
