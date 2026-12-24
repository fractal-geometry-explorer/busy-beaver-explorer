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

/-- Visits one after the other. -/
theorem Ticks.append {s t : Nat} {U V W : Tape} (h : Ticks s U V) (h2 : Ticks t V W) : Ticks (s + t) U W := by
  induction h with
  | zero => rw [Nat.zero_add]; exact h2
  | succ hT _ ih => rw [Nat.succ_add]; exact .succ hT (ih h2)

/-- A gate `g` of `m + 1` words, flag `f`, with the frontier in its first waiting phase right behind it. -/
abbrev rearWaiting (m : Nat) (f : Bool) (X : Tape) : Tape :=
  rep (m + 1) w (cons false (cons f (app [false] (app w (cons false (cons false X))))))

/-- What follows the first word of `rearWaiting (m + 1)`, without its two leading zeros. -/
abbrev rearTail (m : Nat) (f : Bool) (X : Tape) : Tape :=
  cons true (cons false (rep m w (cons false (cons f (app [false] (app w (cons false (cons false X))))))))

/-- At most four visits clear the joint behind `g`, whatever its flag. -/
theorem rear_clears (m : Nat) (f : Bool) (X Y : Tape)
    (hT : Tick (app w (cons false (cons false X))) (app [false, true, false] Y)) :
    ∃ s, s ≤ 4 ∧ Ticks s (rearWaiting m f X) (gateMark m Y) := by
  cases f with
  | false => exact ⟨3, by omega, waiting_clears_0 m X Y hT⟩
  | true => exact ⟨4, by omega, waiting_clears_1 m X Y hT⟩

/-- **A long gate in front clears the joint behind a short one.**  The marker stands in front of a gate A of `n` words,
and behind A is a gate `g` (`m + 2` words, one of which it loses here) with the frontier waiting behind it.  If A has
at least 10 words, then during the single visit in which the marker crosses A, the frontier behind `g` stops waiting
and is the marker (`gateMark m Y`), and `g` gets at least one more visit after that.  `V` is what those `t` further
visits make of it, and it stands behind A (or behind the frontier that now follows A) afterwards. -/
theorem long_gate_clears (n m : Nat) (fA f : Bool) (X Y : Tape) (hn : 10 ≤ n)
    (hT : Tick (app w (cons false (cons false X))) (app [false, true, false] Y))
    (go : ∀ t, ∃ V, Ticks (t + 1) (gateMark m Y) (cons false V)) :
    ∃ t V Q, Ticks (t + 1) (gateMark m Y) (cons false V) ∧ Tick (marked n fA (rearTail m f X)) Q ∧
      (cons false Q = gate0 (n + 1) (app [false] (cons false V)) ∨
       cons false Q = rep (n + 1) w (cons false (cons true (app [false, true, false, true, false] (cons false V))))) := by
  obtain ⟨s, hs, h4⟩ := rear_clears m f X Y hT
  -- the number of visits A hands on is j + 1 or j + 2, at least 5
  have inner : ∀ k, 5 ≤ k → ∃ t V, Ticks (t + 1) (gateMark m Y) (cons false V) ∧
      Ticks k (cons false (cons false (rearTail m f X))) (cons false V) := by
    intro k hk
    obtain ⟨V, hV⟩ := go (k - s - 1)
    refine ⟨k - s - 1, V, hV, ?_⟩
    have := Ticks.append h4 hV
    rwa [show s + (k - s - 1 + 1) = k by omega] at this
  obtain ⟨j, hj⟩ : ∃ j, n = 2 * j + 2 ∨ n = 2 * j + 3 := ⟨(n - 2) / 2, by omega⟩
  cases fA <;> rcases hj with rfl | rfl
  · obtain ⟨t, V, hV, h⟩ := inner (j + 2) (by omega)
    obtain ⟨Q, hQ, e⟩ := marker_pass_0 j _ V h
    exact ⟨t, V, Q, hV, hQ, Or.inr e⟩
  · obtain ⟨t, V, hV, h⟩ := inner (j + 2) (by omega)
    obtain ⟨Q, hQ, e⟩ := marker_wait_0 j _ V h
    exact ⟨t, V, Q, hV, hQ, Or.inl e⟩
  · obtain ⟨t, V, hV, h⟩ := inner (j + 1) (by omega)
    obtain ⟨Q, hQ, e⟩ := marker_wait_1 j _ V h
    exact ⟨t, V, Q, hV, hQ, Or.inl e⟩
  · obtain ⟨t, V, hV, h⟩ := inner (j + 2) (by omega)
    obtain ⟨Q, hQ, e⟩ := marker_pass_1 j _ V h
    exact ⟨t, V, Q, hV, hQ, Or.inr e⟩

end H104920
