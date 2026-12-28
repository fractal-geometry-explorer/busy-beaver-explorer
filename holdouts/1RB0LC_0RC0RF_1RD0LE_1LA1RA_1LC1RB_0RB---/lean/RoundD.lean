import FrontD
import NestRun

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---, the run from state D: one round, for every length of its front

The run from state D is the run of the partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC in the mirror (`Mirror.lean`).
Its start form is

    startD k W  =  0^inf (1110)^k 1101 B> 001110 W        (k even, W the nest of gates)

`round`: the machine goes from `startD k W` to `startD (k + 2) W'`, where W' is what the visits and markers of
`roundOps` leave of W.  They come in three stretches: in each the bar at the left is worked off, two words a visit, and
W gets one visit, the marker, and about k/2 visits.  `rounds_sound` puts any number of rounds together, so `nestRun` of
`NestRun.lean` can work them all out at once.  (The run from state A has another front, whose length stays the same;
see `Cycle.lean`.)
-/

namespace H104920

open TM

/-- The start form of the run from state D. -/
def startD (k : Nat) (W : Tape) : Config :=
  ⟨cons true (cons false (cons true (cons true (rep k [false, true, true, true] blank)))),
    app [false, false, true, true, true, false] W, .B⟩

/-- The visits and markers that W gets in the round from `startD (2 i + 8)`. -/
def roundOps (i : Nat) : List Op :=
  [.block 1 0 0 0, .mark, .block 0 1 (i + 3) 1,
    .block 0 2 1 0, .mark, .block 0 1 (i + 2) 1,
    .block 0 2 1 0, .mark, .block 0 1 (i + 2) 1, .block 0 1 0 0]

/-- The first stretch, for a front of even (c = 0) or odd (c = 1) length. -/
theorem stretch_first (i c : Nat) {W W₁ Z Z' : Tape} {m₁ m₂ m₃ : Nat} (h1 : Vis m₁ W W₁)
    (h2 : Vis m₂ (Joint.mark.put W₁) (app w Z)) (hz : ZZ Z) (h3 : Viss (i + 3) Z Z' m₃) :
    ∃ n, m₁ + m₂ + m₃ ≤ n ∧ steps n (startD (c + 2 * i + 8) W) = some (barCfg (4 + 2 * (i + 2)) c blank (tail Z')) := by
  obtain ⟨R, rfl⟩ := h1.1
  obtain ⟨X, rfl⟩ := hz
  have a1 := d_in (c + 2 * i + 7) R
  obtain ⟨n2, hn2, a2⟩ := h1.frame.2.2
    (cons false (cons true (cons false (cons true (cons true (rep (c + 2 * i + 8) [false, true, true, true] blank))))))
  have a3 := d_turn (c + 2 * i + 5) (app [false, true, false] W₁)
  obtain ⟨n4, hn4, a4⟩ := h2.2.2 (cons false (cons true (cons true (cons false (rep (c + 2 * i + 6) [true, true, true, false]
    (cons false (rep 2 [false, true, true, true] blank)))))))
  have a5 := d_lend (c + 2 * i + 3) X
  obtain ⟨n6, hn6, a6⟩ := enter_visits (i + 2) 4 c blank _ _ _ h3
  rw [show c + 2 * (i + 2) = c + 2 * i + 4 by omega] at a6
  exact ⟨_, by omega, steps_seq trans a1 (steps_seq trans a2 (steps_seq trans a3 (steps_seq trans a4
    (steps_seq trans a5 a6))))⟩

/-- The second (c = 0) and the third (c = 1) stretch. -/
theorem stretch_next (i c : Nat) {Q Q₁ Z Z' : Tape} {m₁ m₂ m₃ : Nat} (h1 : Vis m₁ Q Q₁)
    (h2 : Vis m₂ (Joint.mark.put Q₁) (app w Z)) (hz : ZZ Z) (h3 : Viss (i + 2) Z Z' m₃) :
    ∃ n, m₁ + m₂ + m₃ ≤ n ∧ steps n (barCfg (c + 2 * i + 8) 0 blank (tail (app w Q))) =
      some (barCfg (7 + 2 * (i + 1)) c blank (tail Z')) := by
  obtain ⟨R, rfl⟩ := h1.1
  obtain ⟨X, rfl⟩ := hz
  have a1 := d_again (c + 2 * i + 5) R
  obtain ⟨n2, hn2, a2⟩ := h1.frame.2.2
    (cons false (cons true (cons false (cons true (cons true (cons false (rep (c + 2 * i + 6) [true, true, true, false]
      (cons false (rep 3 [false, true, true, true] blank)))))))))
  have a3 := d_turn2 (c + 2 * i + 3) (app [false, true, false] Q₁)
  obtain ⟨n4, hn4, a4⟩ := h2.2.2 (cons false (cons true (cons true (cons false (rep (c + 2 * i + 4)
    [true, true, true, false] (cons false (rep 5 [false, true, true, true] blank)))))))
  have a5 := d_lend2 (c + 2 * i + 1) X
  obtain ⟨n6, hn6, a6⟩ := enter_visits (i + 1) 7 c blank _ _ _ h3
  rw [show c + 2 * (i + 1) = c + 2 * i + 1 + 1 by omega] at a6
  exact ⟨_, by omega, steps_seq trans a1 (steps_seq trans a2 (steps_seq trans a3 (steps_seq trans a4
    (steps_seq trans a5 a6))))⟩

theorem app_w_inj {X Y : Tape} (h : app w X = app w Y) : X = Y :=
  congrArg (fun T => tail (tail (tail (tail T)))) h

/-- **One round.** -/
theorem round (i : Nat) {W W' : Tape} {m : Nat} (h : Run (roundOps i) W W' m) :
    ∃ n, m ≤ n ∧ steps n (startD (2 * i + 8) W) = some (startD (2 * (i + 1) + 8) W') := by
  obtain ⟨W₁, _, _, ⟨_, _, p₁, _, _, ⟨_, q₁, _, v1, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨W₂, p₂, _, v2, h, rfl⟩ := h
  obtain ⟨_, _, _, ⟨Z, Z', _, p₃, hz, ⟨e1, rfl⟩, v3, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨Q₁, _, _, ⟨Q, _, _, _, hq, ⟨e2, rfl⟩, ⟨_, p₄, _, v4, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨W₃, p₅, _, v5, h, rfl⟩ := h
  obtain ⟨_, _, _, ⟨Y, Y', _, p₆, hy, ⟨e3, rfl⟩, v6, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨U₁, _, _, ⟨U, _, _, _, hu, ⟨e4, rfl⟩, ⟨_, p₇, _, v7, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨W₄, p₈, _, v8, h, rfl⟩ := h
  obtain ⟨_, _, _, ⟨V, V', _, p₉, hv, ⟨e5, rfl⟩, v9, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨_, _, _, ⟨X, _, _, _, hx, ⟨e6, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h
  obtain rfl := e1
  obtain rfl := e3
  obtain rfl := e5
  obtain rfl : app w Q = Z' := app_w_inj e2
  obtain rfl : app w U = Y' := app_w_inj e4
  obtain rfl : _ = V' := app_w_inj e6
  obtain ⟨n1, hn1, s1⟩ := stretch_first i 0 v1 v2 hz v3
  obtain ⟨n2, hn2, s2⟩ := stretch_next i 0 v4 v5 hy v6
  obtain ⟨n3, hn3, s3⟩ := stretch_next i 1 v7 v8 hv v9
  obtain ⟨R, rfl⟩ := hx
  have s4 := d_out (2 * i + 8) R
  rw [show 0 + 2 * i + 8 = 2 * i + 8 by omega, show 4 + 2 * (i + 2) = 0 + 2 * i + 8 by omega] at s1
  rw [show 7 + 2 * (i + 1) = 1 + 2 * i + 8 by omega] at s2
  rw [show 7 + 2 * (i + 1) = 2 * i + 8 + 1 by omega] at s3
  exact ⟨_, by omega, steps_seq trans s1 (steps_seq trans s2 (steps_seq trans s3 s4))⟩

/-- The operations of `r` rounds, the first one from `startD (2 i + 8)`. -/
def rounds : Nat → Nat → List Op
  | _, 0 => []
  | i, r + 1 => roundOps i ++ rounds (i + 1) r

theorem run_split : ∀ (a b : List Op) {W W' : Tape} {m : Nat}, Run (a ++ b) W W' m →
    ∃ V m₁ m₂, Run a W V m₁ ∧ Run b V W' m₂ ∧ m = m₁ + m₂
  | [], _, W, _, m, h => ⟨W, 0, m, ⟨rfl, rfl⟩, h, by omega⟩
  | o :: a, b, _, _, _, h => by
    obtain ⟨V, m₁, _, h1, h2, rfl⟩ := h
    obtain ⟨U, p₁, p₂, h3, h4, rfl⟩ := run_split a b h2
    exact ⟨U, m₁ + p₁, p₂, ⟨V, m₁, p₁, h1, h3, rfl⟩, h4, by omega⟩

/-- The visits and the marker that W gets in a round from `startD (2 i + 9)`. -/
def oddOps (i : Nat) : List Op := [.block 1 0 0 0, .mark, .block 0 1 (i + 3) 0]

/-- **One round of a front of odd length.**  It has the first stretch only, and the front is the same afterwards. -/
theorem round_odd (i : Nat) {W W' : Tape} {m : Nat} (h : Run (oddOps i) W W' m) :
    ∃ n, m ≤ n ∧ steps n (startD (2 * i + 9) W) = some (startD (2 * i + 9) W') := by
  obtain ⟨W₁, _, _, ⟨_, _, p₁, _, _, ⟨_, q₁, _, v1, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨W₂, p₂, _, v2, h, rfl⟩ := h
  obtain ⟨_, _, _, ⟨Z, Z', _, p₃, hz, ⟨rfl, rfl⟩, v3, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨n1, hn1, s1⟩ := stretch_first i 1 v1 v2 hz v3
  obtain ⟨R, rfl⟩ := v3.zz hz
  have s4 := d_out (2 * i + 7) R
  rw [show 1 + 2 * i + 8 = 2 * i + 9 by omega, show 4 + 2 * (i + 2) = 2 * i + 7 + 1 by omega] at s1
  exact ⟨_, by omega, steps_seq trans s1 s4⟩

/-- **Any number of rounds.** -/
theorem rounds_sound : ∀ (r i : Nat) {W W' : Tape} {m : Nat}, Run (rounds i r) W W' m →
    ∃ n, m ≤ n ∧ steps n (startD (2 * i + 8) W) = some (startD (2 * (i + r) + 8) W')
  | 0, _, _, _, _, ⟨h1, h2⟩ => ⟨0, by omega, by rw [h1]; rfl⟩
  | r + 1, i, _, _, _, h => by
    obtain ⟨V, m₁, m₂, h1, h2, rfl⟩ := run_split _ _ h
    obtain ⟨n1, hn1, s1⟩ := round i h1
    obtain ⟨n2, hn2, s2⟩ := rounds_sound r (i + 1) h2
    rw [show i + 1 + r = i + (r + 1) by omega] at s2
    exact ⟨n1 + n2, by omega, steps_seq trans s1 s2⟩

/-- **Any number of rounds of a front of odd length.** -/
theorem rounds_odd_sound (i : Nat) : ∀ (r : Nat) {W W' : Tape} {m : Nat}, Run (List.replicate r (oddOps i)).flatten W W' m →
    ∃ n, m ≤ n ∧ steps n (startD (2 * i + 9) W) = some (startD (2 * i + 9) W')
  | 0, _, _, _, ⟨h1, h2⟩ => ⟨0, by omega, by rw [h1]; rfl⟩
  | r + 1, _, _, _, h => by
    rw [List.replicate_succ, List.flatten_cons] at h
    obtain ⟨V, m₁, m₂, h1, h2, rfl⟩ := run_split _ _ h
    obtain ⟨n1, hn1, s1⟩ := round_odd i h1
    obtain ⟨n2, hn2, s2⟩ := rounds_odd_sound i r h2
    exact ⟨n1 + n2, by omega, steps_seq trans s1 s2⟩

/-- The start form of the run from state A (`Cycle.lean`) is a front of 189 words, with a first gate of 633 words. -/
theorem startOf_eq {Y : Tape} (hY : ZZ Y) : startOf Y = startD 189 (gT 633 false .none Y) := by
  obtain ⟨X, rfl⟩ := hY
  unfold startOf startD gT Joint.put
  rfl

end H104920
