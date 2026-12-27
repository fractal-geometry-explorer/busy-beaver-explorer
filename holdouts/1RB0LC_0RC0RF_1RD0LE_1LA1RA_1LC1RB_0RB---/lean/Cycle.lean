import FrontierGate

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the run is one cycle, repeated

Written by hand on top of `Frontier.lean` (generated) and `FrontierGate.lean`.

    startCfg R  =  0^inf (1110)^189 1101 B> 001110 (0010)^633 0 0 R

is the form the machine keeps coming back to.  `cycle`: if the part `0 R` behind the first gate answers the visits it
gets (one, then 317 without its first word, then 46 with the marker in front), the machine goes from `startCfg R` to
`startCfg R'`, where `0 R'` is what those visits leave.  `cycle_forever`: if a set of such parts is closed under this,
the machine never halts from any of them.

Not proved: that the run from blank tape has a closed set.  Some small nests do halt (decode/NOTES.md, "Gates run
out"), so the set has to say something about the lengths of the gates.
-/

namespace H104920

open TM

/-- The start form of the cycle. -/
def startCfg (R : Tape) : Config :=
  ⟨cons true (cons false (cons true (cons true (rep 189 [false, true, true, true] blank)))),
    app [false, false, true, true, true, false] (rep 633 w (cons false (cons false R))), .B⟩

/-- A gate with its flag at 1 answers by clearing it. -/
theorem gate1_tick (n : Nat) (R : Tape) :
    ∃ Q, Tick (rep (n + 1) w (cons false (cons true R))) Q ∧ cons false Q = gate0 n R :=
  ⟨_, fun L => ⟨_, gate_flag1 n L R⟩, zz_rot (n + 1) R⟩

/-- A gate with its flag at 0 hands the visit on and sets the flag. -/
theorem gate0_tick (n : Nat) (R R2 : Tape) (hT : Tick (cons false (cons false R)) R2) :
    Tick (gate0 n (cons false R)) (cons false (cons true (cons false (rep n w (cons false (cons true R2)))))) := by
  intro L
  obtain ⟨m, hm⟩ := hT (cons false (cons true (cons true (cons false (rep n [true, true, true, false] (cons true L))))))
  have h1 := gate_in n L R
  have h3 := gate_out n L R2
  rw [← left_rot n L] at h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans hm h3)⟩

/-- `2 t` visits to a gate with its flag at 1 are `t` visits to the part behind it, as long as that part starts
with `0 0` each time. -/
theorem gate_ticks (n : Nat) : ∀ (t : Nat) (R R' : Tape),
    TicksZ t (cons false R) (cons false R') →
    Ticks (2 * t) (rep (n + 1) w (cons false (cons true R))) (rep (n + 1) w (cons false (cons true R')))
  | 0, R, R', h => by
    have : R = R' := congrArg tail h.eq0
    subst this
    exact .zero _
  | t + 1, R, R', h => by
    obtain ⟨X, R2, e, hT, h2⟩ := h.eqS
    obtain rfl : R = cons false X := congrArg tail e
    obtain ⟨Q, h3, hQ⟩ := gate1_tick n (cons false X)
    have h4 := gate0_tick n X R2 hT
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
    refine .succ h3 ?_
    rw [hQ]
    exact .succ h4 (gate_ticks n t R2 R' h2)

set_option maxRecDepth 20000 in
/-- **One cycle.** -/
theorem cycle (R Z R2 R3 : Tape)
    (h1 : Tick (cons false (cons false R)) (app [false, true, false, false, false] Z))
    (h2 : Ticks 317 (cons false (cons false Z)) (cons false R2))
    (h3 : TicksZ 46 (app [false, false, true, false, true, false] (cons false R2)) (cons false R3)) :
    ∃ n, 0 < n ∧ steps n (startCfg (cons false R)) = some (startCfg R3) := by
  -- first visit: the waiting frontier at the front passes one tick on
  have a1 := top_in (cons true (cons false (rep 632 w (cons false (cons false (cons false R))))))
  obtain ⟨n2, a2⟩ := gate0_tick 633 R _ h1
    (cons false (cons true (cons false (cons true (cons true (rep 189 [false, true, true, true] blank))))))
  have a3 := top_turn (cons false (cons true (cons false (rep 633 w (cons false (cons true
    (app [false, true, false, false, false] Z)))))))
  -- second visit: the marker over the first gate
  obtain ⟨Q, h4, hQ⟩ := marker_pass_1 315 Z R2 h2
  obtain ⟨n4, a4⟩ := h4 (cons false (cons true (cons true (cons false (rep 187 [true, true, true, false]
    (cons false (rep 2 [false, true, true, true] blank)))))))
  obtain rfl : Q = app [false, true, false] (rep 633 w (cons false (cons true
      (app [false, true, false, true, false] (cons false R2))))) := congrArg tail hQ
  have a5 := top_lend (cons true (cons false (rep 632 w (cons false (cons true
      (app [false, true, false, true, false] (cons false R2)))))))
  -- 92 more visits
  have h5 := gate_ticks 632 46 (app [false, true, false, true, false] (cons false R2)) R3 h3
  obtain ⟨n6, a6⟩ := enter_ticks 91 4 3 blank _
    (app [false, true, false] (rep 632 w (cons false (cons true R3)))) h5
  have a7 := top_reset R3
  have a8 := steps_seq trans a1 (steps_seq trans a2 (steps_seq trans a3 (steps_seq trans a4
    (steps_seq trans a5 (steps_seq trans a6 a7)))))
  refine ⟨_, ?_, a8.trans ?_⟩
  · omega
  · exact congrArg some (congrArg (fun T => (⟨_, T, St.B⟩ : Config))
      (congrArg (app [false, false, true, true, true, false]) (z_rot' 630 (cons false R3))))

/-- A set of parts closed under the cycle never lets the machine halt. -/
theorem cycle_forever (P : Tape → Prop)
    (hP : ∀ R, P R → ∃ R', P R' ∧ ∃ n, 0 < n ∧ steps n (startCfg R) = some (startCfg R'))
    (R : Tape) (hR : P R) : ¬ TM.Halts trans (startCfg R) := by
  have key : ∀ k, ∀ R, P R → ∃ m c, k ≤ m ∧ steps m (startCfg R) = some c := by
    intro k
    induction k with
    | zero => exact fun R _ => ⟨0, _, Nat.le_refl 0, rfl⟩
    | succ k ih =>
      intro R hR
      obtain ⟨R', hR', n, hn, h⟩ := hP R hR
      obtain ⟨m, c, hm, h2⟩ := ih R' hR'
      exact ⟨n + m, c, by omega, steps_seq trans h h2⟩
  refine not_halts_of_forall trans fun n => ?_
  obtain ⟨m, c, hm, h⟩ := key n R hR
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  exact steps_le trans h

end H104920
