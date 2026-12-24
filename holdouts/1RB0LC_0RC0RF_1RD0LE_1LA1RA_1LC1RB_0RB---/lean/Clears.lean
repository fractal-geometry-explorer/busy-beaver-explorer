import Cycle

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: a waiting frontier does not stay

Written by hand.  Every halt found with one short gate between two long ones starts with the frontier waiting behind
the short gate as well as in front of it (decode/NOTES.md).  Here: a frontier waiting behind a gate, short or long,
has left its waiting phases after three visits to that gate (four if the gate's flag is 1), and stands there as the
marker.  Since a marker crossing a gate of `n` words gives the part behind about `n / 2` visits
(`marker_wait_0/1`, `marker_pass_0/1`), a long gate in front leaves time for this.
-/

namespace H104920

open TM

/-- The gate of `n + 1` words with its flag at 1 and the marker behind it, in front of `Y`. -/
abbrev gateMark (n : Nat) (Y : Tape) : Tape :=
  rep (n + 1) w (cons false (cons true (app [false, true, false, true, false] Y)))

/-- Three visits take the frontier from its first waiting phase to the marker.  The part `0010 0010 00 X` behind has
lost its first word, and has had one visit (`hT`). -/
theorem waiting_clears_0 (n : Nat) (X Y : Tape)
    (hT : Tick (app w (cons false (cons false X))) (app [false, true, false] Y)) :
    Ticks 3 (gate0 n (app [false] (app w (cons false (cons false X))))) (gateMark n Y) := by
  obtain ⟨R1, t1, e1⟩ := wait0_tick n (cons false (cons false X))
  obtain ⟨R2, t2, e2⟩ := wait1_tick n (cons false (cons false X))
  obtain ⟨R3, t3, e3⟩ := wait2_tick n X Y hT
  refine .succ t1 ?_
  rw [e1]
  refine .succ t2 ?_
  rw [e2]
  refine .succ t3 ?_
  rw [e3]
  exact .zero _

/-- The same with the gate's flag at 1: one visit more. -/
theorem waiting_clears_1 (n : Nat) (X Y : Tape)
    (hT : Tick (app w (cons false (cons false X))) (app [false, true, false] Y)) :
    Ticks 4 (rep (n + 1) w (cons false (cons true (app [false] (app w (cons false (cons false X)))))))
      (gateMark n Y) := by
  obtain ⟨Q, t, e⟩ := gate1_tick n (app [false] (app w (cons false (cons false X))))
  refine .succ t ?_
  rw [e]
  exact waiting_clears_0 n X Y hT

end H104920
