import Orbit

/-!
# The wall: a stretch of lone ones with two in upper places stops every walk

The walk of the closed map (`walkAux`, `DeltaBound.lean`) reads the digit pairs (lower, upper) of the counter from the
bottom.  Once a borrow is pending, a pair 00 is skipped and the borrow kept, a lone 1 in the lower place (pair 10 in
(lower, upper) order) gives a term and leaves the mode as it is, and a lone 1 in the upper place stops the walk in
mode O and turns mode Q into O; the borrow is pending again after every term.  So a walk that reaches a stretch of
such pairs, after a pair 00, stops at the second upper-place one at the latest (`walk_stops_at_stretch`).

`nextS_ne_none_of_stretch`: if the digit pairs of the counter end in a pair 00, then a stretch without a pair 11 that
holds at least two upper-place ones, then at least two more pairs, the map's next state exists.  With
`halts_only_if_orbit_stops` (`Orbit.lean`): **if the machine halts from blank tape, some state of the orbit of the
closed map from s4 has no such top** (`halts_only_if_some_top_open`).  Above its low part the counter of the run is
mostly lone ones (the sentinels of earlier rebuilds), so a halt needs the upper-place ones among them to run out: the
coin-flip question of `WALL.md`.
-/

set_option linter.unusedVariables false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

/-- Upper-place lone ones of a list of digit pairs (lower, upper). -/
def ups (l : List (Bool × Bool)) : Nat := l.countP (· = (false, true))

/-- In a stretch without pairs 11, entered with a borrow pending, the walk stops by the second upper-place one (by
the first in mode O), after reading at most the stretch. -/
theorem stop_in_stretch : ∀ (l r : List (Bool × Bool)) (S : Mode) (flag : Bool) (k p d : Nat),
    (∀ x ∈ l, x ≠ (true, true)) → (if S = .O then 1 else 2) ≤ ups l → r ≠ [] →
    ∃ i b δ, walkAux (l ++ r) S flag true k p d = some (i, b, δ) ∧ i ≤ p + k + l.length
  | [], r, S, flag, k, p, d, _, hu, _ => by cases S <;> simp [ups] at hu
  | x :: l, r, S, flag, k, p, d, hx, hu, hr => by
    have hl : ∀ y ∈ l, y ≠ (true, true) := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨a, c⟩ := x
    rw [List.cons_append, walkAux_cons]
    cases a <;> cases c
    · -- pair 00: skipped, borrow kept
      have hu' : (if S = .O then 1 else 2) ≤ ups l := by simpa [ups] using hu
      obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r S flag (k + 1) p d hl hu' hr
      exact ⟨i, b, δ, by simpa [lower, pv] using h, by simp; omega⟩
    · -- pair (0, 1): an upper-place one
      cases S with
      | O =>
        cases e : l ++ r with
        | nil => exact absurd (List.append_eq_nil_iff.mp e).2 hr
        | cons y t =>
          refine ⟨p + k + 1, y.1, d * 2 ^ (5 * (k + 1)) + termStop k y.1, ?_, by simp⟩
          simp [lower, pv]
      | Q =>
        have hu' : (if Mode.O = .O then 1 else 2) ≤ ups l := by simp [ups] at hu ⊢; omega
        obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r .O flag 0 (p + k + 1) _ hl hu' hr
        exact ⟨i, b, δ, by simpa [lower, pv] using h, by simp; omega⟩
    · -- pair (1, 0): a lower-place one
      have hu' : (if S = .O then 1 else 2) ≤ ups l := by simpa [ups] using hu
      cases S with
      | O =>
        obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r .O flag 0 (p + k + 1) _ hl hu' hr
        exact ⟨i, b, δ, by simpa [lower, pv] using h, by simp; omega⟩
      | Q =>
        obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r .Q true 0 (p + k + 1) _ hl hu' hr
        exact ⟨i, b, δ, by simpa [lower, pv] using h, by simp; omega⟩
    · exact absurd rfl (hx _ (List.mem_cons_self))

/-- A pair 00 followed by such a stretch stops the walk, whatever its mode and borrow. -/
theorem stop_after_zero (l r : List (Bool × Bool)) (S : Mode) (flag borrow : Bool) (k p d : Nat)
    (hl : ∀ x ∈ l, x ≠ (true, true)) (hu : 2 ≤ ups l) (hr : r ≠ []) :
    ∃ i b δ, walkAux ((false, false) :: l ++ r) S flag borrow k p d = some (i, b, δ) ∧ i ≤ p + k + 1 + l.length := by
  have hu1 : ∀ S' : Mode, (if S' = .O then 1 else 2) ≤ ups l := fun S' => by cases S' <;> simp <;> omega
  rw [List.cons_append, walkAux_cons]
  cases borrow
  · cases S with
    | O =>
      obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r .O flag 0 (p + k + 1) _ hl (hu1 _) hr
      exact ⟨i, b, δ, by simpa [lower, pv] using h, by omega⟩
    | Q =>
      obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r .Q true 0 (p + k + 1) _ hl (hu1 _) hr
      exact ⟨i, b, δ, by simpa [lower, pv] using h, by omega⟩
  · obtain ⟨i, b, δ, h, hi⟩ := stop_in_stretch l r S flag (k + 1) p d hl (hu1 _) hr
    exact ⟨i, b, δ, by simpa [lower, pv] using h, by omega⟩

/-- Whatever the walk does below: it stops in the pairs `pre`, or it reaches the pair 00 and then stops in the stretch.
Either way it stops after at most `pre.length + 1 + l.length` pairs. -/
theorem walk_stops_at_stretch : ∀ (pre l r : List (Bool × Bool)) (S : Mode) (flag borrow : Bool) (k p d : Nat),
    (∀ x ∈ l, x ≠ (true, true)) → 2 ≤ ups l → r ≠ [] →
    ∃ i b δ, walkAux (pre ++ (false, false) :: l ++ r) S flag borrow k p d = some (i, b, δ) ∧
      i ≤ p + k + pre.length + 1 + l.length
  | [], l, r, S, flag, borrow, k, p, d, hl, hu, hr => by
    obtain ⟨i, b, δ, h, hi⟩ := stop_after_zero l r S flag borrow k p d hl hu hr
    exact ⟨i, b, δ, by simpa using h, by simp; omega⟩
  | x :: pre, l, r, S, flag, borrow, k, p, d, hl, hu, hr => by
    simp only [List.cons_append]
    rw [walkAux_cons]
    dsimp only
    split
    · obtain ⟨i, b, δ, h, hi⟩ := walk_stops_at_stretch pre l r S flag _ (k + 1) p d hl hu hr
      exact ⟨i, b, δ, h, by simp; omega⟩
    · cases S with
      | O =>
        dsimp only
        split
        · cases e : pre ++ (false, false) :: l ++ r with
          | nil => simp at e
          | cons y t => exact ⟨_, _, _, rfl, by simp; omega⟩
        · obtain ⟨i, b, δ, h, hi⟩ := walk_stops_at_stretch pre l r _ _ _ 0 (p + k + 1) _ hl hu hr
          exact ⟨i, b, δ, h, by simp; omega⟩
      | Q =>
        obtain ⟨i, b, δ, h, hi⟩ := walk_stops_at_stretch pre l r _ _ _ 0 (p + k + 1) _ hl hu hr
        exact ⟨i, b, δ, h, by simp; omega⟩

theorem pairsOf_length : ∀ N : List Bool, 2 * (pairsOf N).length ≤ N.length + 1
  | [] => by simp [pairsOf]
  | [a] => by simp [pairsOf]
  | a :: b :: t => by simp only [pairsOf, List.length_cons]; have := pairsOf_length t; omega

/-- **A top that stops every walk.**  If the digit pairs of the counter are `pre`, a pair 00, a stretch without pairs
11 holding at least two upper-place ones, and at least two more pairs, the closed map's next state exists. -/
theorem nextS_ne_none_of_stretch (s : MState) (pre l r : List (Bool × Bool))
    (hN : pairsOf s.2.1 = pre ++ (false, false) :: l ++ r)
    (hl : ∀ x ∈ l, x ≠ (true, true)) (hu : 2 ≤ ups l) (hr : 2 ≤ r.length) : nextS s ≠ none := by
  obtain ⟨h, N, n⟩ := s
  have hr0 : r ≠ [] := by intro e; subst e; simp at hr
  obtain ⟨i, b, δ, hw, hi⟩ := walk_stops_at_stretch pre l r (if h then .Q else .O) false false 0 0 0 hl hu hr0
  have hlen := pairsOf_length N
  have hP : (pairsOf N).length = pre.length + 1 + l.length + r.length := by
    rw [show pairsOf N = pairsOf (h, N, n).2.1 from rfl, hN]; simp; omega
  have hw' : walk h (pairsOf N) = some (i, b, δ) := by
    rw [show pairsOf N = pairsOf (h, N, n).2.1 from rfl, hN]; exact hw
  have hi2 : 2 * i + 2 ≤ N.length := by omega
  simp only [nextS, hw', hi2, ite_true]
  simp

/-- **Halting needs a top with at most one upper-place lone one.**  If the machine halts from blank tape, some state
of the orbit of the closed map from s4 has a counter whose digit pairs cannot be split as in
`nextS_ne_none_of_stretch`. -/
theorem halts_only_if_some_top_open (hH : HaltsFromBlank) :
    ∃ k s, orb s4 k = some s ∧ ∀ pre l r : List (Bool × Bool), pairsOf s.2.1 = pre ++ (false, false) :: l ++ r →
      (∀ x ∈ l, x ≠ (true, true)) → 2 ≤ r.length → ups l ≤ 1 := by
  obtain ⟨k, hk⟩ := halts_only_if_orbit_stops hH
  -- the last defined state of the orbit
  have : ∃ m s, orb s4 m = some s ∧ nextS s = none := by
    induction k with
    | zero => simp [orb] at hk
    | succ k ih =>
      cases e : orb s4 k with
      | none => exact ih e
      | some s => exact ⟨k, s, e, by simpa [orb, e] using hk⟩
  obtain ⟨m, s, hs, hn⟩ := this
  refine ⟨m, s, hs, fun pre l r hN hl hr => ?_⟩
  apply Classical.byContradiction
  intro hu
  exact nextS_ne_none_of_stretch s pre l r hN hl (by omega) hr hn

end H49767
