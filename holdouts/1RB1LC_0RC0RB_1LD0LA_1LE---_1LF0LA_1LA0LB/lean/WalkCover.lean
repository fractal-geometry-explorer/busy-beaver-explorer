import WalkCoverKit

/-! Written by `py/gen_cover.py`; do not edit.  Some step applies at every corresponding state where the walk goes on. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

theorem lead_split_T (X : List Bool) : ∃ t Xr, X = rf t true ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = false :: Z) := by
  simpa using lead_split true X

theorem lead_split_F (X : List Bool) : ∃ t Xr, X = rf t false ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = true :: Z) := by
  simpa using lead_split false X


theorem fire_0001h5_z0_v0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false (rf (2 * r + 2) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_z0_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_z0_v0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_z0_v1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false (rf (2 * r + 2) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_z0_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_z0_v1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_z1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ vv) :
    stepW [true, false, false, false] false (rf (2 * r + 2) false ++ ([true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_z1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_z1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h5_a0_v0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false (rf (2 * r + 3) false ++ ([true, false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_a0_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_a0_v0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_a0_v1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false (rf (2 * r + 3) false ++ ([true, false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_a0_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_a0_v1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_a1_v0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false (rf (2 * r + 3) false ++ ([true, false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_a1_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_a1_v0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, true] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_a1_v1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false (rf (2 * r + 3) false ++ ([true, false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h5_a1_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_a1_v1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, true] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_01_v0 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false ([true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_01_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_01_v0
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_01_v1 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false ([true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_01_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_01_v1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_11 (Y : List Bool) (lv vv : Nat) (hg : 4 ≤ vv) :
    stepW [true, false, false, false] false ([true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_11 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_11
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h5_0010_v0 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false ([false, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_0010_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_0010_v0
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_0010_v1 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false ([false, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_0010_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_0010_v1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_1010_v0 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false ([false, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_1010_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_1010_v0
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_1010_v1 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] false ([false, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h5_1010_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_1010_v1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h5_c (r : Nat) (s : Nat) (Z : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 6) ≤ vv) :
    stepW [true, false, false, false] false (rf (2 * r + 3) false ++ ([true] ++ (rf (s + 1) true ++ ([false] ++ Z)))) lv vv ≠ none := by
  refine stepW_some f_0001h5_c (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_c
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [] _ r (by decide)]
  dsimp only
  rw [matchC_pat]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h5_c1 (s : Nat) (Z : List Bool) (lv vv : Nat) (hg : 16 ≤ vv) :
    stepW [true, false, false, false] false ([false, true] ++ (rf (s + 1) true ++ ([false] ++ Z))) lv vv ≠ none := by
  refine stepW_some f_0001h5_c1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h5_c1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [matchC_pat]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h7_z0_v0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true (rf (2 * r + 2) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_z0_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_z0_v0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_z0_v1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true (rf (2 * r + 2) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_z0_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_z0_v1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_z1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ vv) :
    stepW [true, false, false, false] true (rf (2 * r + 2) false ++ ([true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_z1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_z1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h7_a0_v0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true (rf (2 * r + 3) false ++ ([true, false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_a0_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_a0_v0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_a0_v1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true (rf (2 * r + 3) false ++ ([true, false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_a0_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_a0_v1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, false] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_a1_v0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true (rf (2 * r + 3) false ++ ([true, false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_a1_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_a1_v0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, true] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_a1_v1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 5) ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true (rf (2 * r + 3) false ++ ([true, false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_0001h7_a1_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_a1_v1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false, true] _ r (by decide)]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_01_v0 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true ([true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_01_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_01_v0
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_01_v1 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true ([true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_01_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_01_v1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_11 (Y : List Bool) (lv vv : Nat) (hg : 4 ≤ vv) :
    stepW [true, false, false, false] true ([true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_11 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_11
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h7_0010_v0 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true ([false, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_0010_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_0010_v0
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_0010_v1 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true ([false, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_0010_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_0010_v1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_1010_v0 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 0) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true ([false, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_1010_v0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_1010_v0
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_1010_v1 (Y : List Bool) (lv vv : Nat) (hg : 8 ≤ (vv / 2)) (hp : vv % 2 = 1) (h1 : 1 ≤ lv) :
    stepW [true, false, false, false] true ([false, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_0001h7_1010_v1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_1010_v1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos ⟨hp, h1, hg⟩]
  exact Option.some_ne_none _

theorem fire_0001h7_c (r : Nat) (s : Nat) (Z : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 6) ≤ vv) :
    stepW [true, false, false, false] true (rf (2 * r + 3) false ++ ([true] ++ (rf (s + 1) true ++ ([false] ++ Z)))) lv vv ≠ none := by
  refine stepW_some f_0001h7_c (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_c
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [] _ r (by decide)]
  dsimp only
  rw [matchC_pat]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_0001h7_c1 (s : Nat) (Z : List Bool) (lv vv : Nat) (hg : 16 ≤ vv) :
    stepW [true, false, false, false] true ([false, true] ++ (rf (s + 1) true ++ ([false] ++ Z))) lv vv ≠ none := by
  refine stepW_some f_0001h7_c1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_0001h7_c1
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [matchC_pat]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_e (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 3) ≤ vv) :
    stepW [true, false, false] true (rf (2 * r + 2) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_001h7_e (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_e
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_o0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ vv) :
    stepW [true, false, false] true (rf (2 * r + 3) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_001h7_o0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_o0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_o1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ vv) :
    stepW [true, false, false] true (rf (2 * r + 3) false ++ ([true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_001h7_o1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_o1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_e0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 3) ≤ vv) :
    stepW [true, false, false] true (rf (2 * r + 2) false ++ ([true, true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_001h7_e0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_e0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [true, false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_e1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 3) ≤ vv) :
    stepW [true, false, false] true (rf (2 * r + 2) false ++ ([true, true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_001h7_e1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_e1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [true, true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_01 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false] true ([true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_001h7_01 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_01
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_001h7_010 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ vv) :
    stepW [true, false, false] true ([false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_001h7_010 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_010
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_110 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ vv) :
    stepW [true, false, false] true ([false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_001h7_110 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_110
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_001h7_011 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false] true ([true, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_001h7_011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_001h7_111 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false] true ([true, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_001h7_111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_001h7_111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h5_oo (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, false, false, true] false (rf (2 * r + 5) true ++ ([false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h5_oo (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_oo
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_e0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 0) ≤ vv) :
    stepW [true, false, false, true] false (rf (2 * r + 4) true ++ ([false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h5_e0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_e0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 4 false [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_e1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 0) ≤ vv) :
    stepW [true, false, false, true] false (rf (2 * r + 4) true ++ ([false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h5_e1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_e1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 4 false [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_o0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, false, false, true] false (rf (2 * r + 5) true ++ ([false, true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h5_o0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_o0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [true, false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_o1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, false, false, true] false (rf (2 * r + 5) true ++ ([false, true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h5_o1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_o1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [true, true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_00 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] false ([false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_00 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_00
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h5_10 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] false ([false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_10 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_10
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h5_001 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] false ([true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_001 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_001
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h5_0011 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] false ([true, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_0011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_0011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_1011 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] false ([true, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_1011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_1011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_0101 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] false ([true, false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_0101 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_0101
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h5_1101 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] false ([true, false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_1101 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_1101
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h5_00111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] false ([true, true, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_00111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_00111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_010111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] false ([true, true, true, false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_010111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_010111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h5_110111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] false ([true, true, true, false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h5_110111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h5_110111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_oo (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, false, false, true] true (rf (2 * r + 5) true ++ ([false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h7_oo (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_oo
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_e0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 0) ≤ vv) :
    stepW [true, false, false, true] true (rf (2 * r + 4) true ++ ([false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h7_e0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_e0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 4 false [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_e1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 0) ≤ vv) :
    stepW [true, false, false, true] true (rf (2 * r + 4) true ++ ([false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h7_e1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_e1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 4 false [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_o0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, false, false, true] true (rf (2 * r + 5) true ++ ([false, true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h7_o0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_o0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [true, false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_o1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, false, false, true] true (rf (2 * r + 5) true ++ ([false, true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1001h7_o1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_o1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [true, true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_00 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] true ([false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_00 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_00
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h7_10 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] true ([false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_10 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_10
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h7_001 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] true ([true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_001 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_001
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h7_0011 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] true ([true, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_0011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_0011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_1011 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] true ([true, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_1011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_1011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_0101 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] true ([true, false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_0101 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_0101
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h7_1101 (Y : List Bool) (lv vv : Nat) :
    stepW [true, false, false, true] true ([true, false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_1101 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_1101
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1001h7_00111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] true ([true, true, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_00111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_00111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_010111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] true ([true, true, true, false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_010111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_010111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1001h7_110111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, false, false, true] true ([true, true, true, false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1001h7_110111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1001h7_110111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_oo (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 2) ≤ vv) :
    stepW [true, true] true (rf (2 * r + 5) true ++ ([false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_11h7_oo (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_oo
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_e0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, true] true (rf (2 * r + 4) true ++ ([false, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_11h7_e0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_e0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 4 false [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_e1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 1) ≤ vv) :
    stepW [true, true] true (rf (2 * r + 4) true ++ ([false, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_11h7_e1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_e1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 4 false [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_o0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 2) ≤ vv) :
    stepW [true, true] true (rf (2 * r + 5) true ++ ([false, true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_11h7_o0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_o0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [true, false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_o1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 2) ≤ vv) :
    stepW [true, true] true (rf (2 * r + 5) true ++ ([false, true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_11h7_o1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_o1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat true 5 false [true, true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_00 (Y : List Bool) (lv vv : Nat) :
    stepW [true, true] true ([false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_00 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_00
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_11h7_10 (Y : List Bool) (lv vv : Nat) :
    stepW [true, true] true ([false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_10 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_10
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_11h7_001 (Y : List Bool) (lv vv : Nat) :
    stepW [true, true] true ([true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_001 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_001
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_11h7_0011 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, true] true ([true, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_0011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_0011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_1011 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, true] true ([true, true, false, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_1011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_1011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_0101 (Y : List Bool) (lv vv : Nat) :
    stepW [true, true] true ([true, false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_0101 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_0101
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_11h7_1101 (Y : List Bool) (lv vv : Nat) :
    stepW [true, true] true ([true, false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_1101 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_1101
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_11h7_00111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, true] true ([true, true, true, false, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_00111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_00111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_010111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, true] true ([true, true, true, false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_010111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_010111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_11h7_110111 (Y : List Bool) (lv vv : Nat) (hg : 1 ≤ vv) :
    stepW [true, true] true ([true, true, true, false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_11h7_110111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_11h7_110111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_e (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 3) ≤ vv) :
    stepW [true] false (rf (2 * r + 2) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1h5_e (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_e
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_o0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ vv) :
    stepW [true] false (rf (2 * r + 3) false ++ ([true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1h5_o0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_o0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_o1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 4) ≤ vv) :
    stepW [true] false (rf (2 * r + 3) false ++ ([true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1h5_o1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_o1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 3 true [true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_e0 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 3) ≤ vv) :
    stepW [true] false (rf (2 * r + 2) false ++ ([true, true, false] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1h5_e0 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_e0
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [true, false] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_e1 (r : Nat) (Y : List Bool) (lv vv : Nat) (hg : 2 ^ (2 * r + 3) ≤ vv) :
    stepW [true] false (rf (2 * r + 2) false ++ ([true, true, true] ++ Y)) lv vv ≠ none := by
  refine stepW_some f_1h5_e1 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_e1
  rw [if_pos ⟨rfl, rfl⟩, matchRun_pat false 2 true [true, true] _ r (by decide)]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_01 (Y : List Bool) (lv vv : Nat) :
    stepW [true] false ([true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1h5_01 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_01
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1h5_010 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ vv) :
    stepW [true] false ([false, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1h5_010 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_010
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_110 (Y : List Bool) (lv vv : Nat) (hg : 2 ≤ vv) :
    stepW [true] false ([false, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1h5_110 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_110
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos hg]
  exact Option.some_ne_none _

theorem fire_1h5_011 (Y : List Bool) (lv vv : Nat) :
    stepW [true] false ([true, true, false] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1h5_011 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_011
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem fire_1h5_111 (Y : List Bool) (lv vv : Nat) :
    stepW [true] false ([true, true, true] ++ Y) lv vv ≠ none := by
  refine stepW_some f_1h5_111 (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_
  unfold f_1h5_111
  rw [if_pos ⟨rfl, rfl⟩, stripL_app _ _]
  dsimp only
  rw [if_pos trivial]
  exact Option.some_ne_none _

theorem cover_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (R).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (R).length)
    (hw : walkAux (pairsOf (R)) .Q false false 0 p d = some (i, b, δ)) :
    stepW [true] false X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_F X
  rcases (by omega : t < 2 ∨ 2 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (0) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf ([]) = [] := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([])) .Q false false 0 p d = none := by
          rw [hP]
          calc walkAux ([]) .Q false false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([])) .Q false false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hR := inc_eq_rf (0) R ([]) hXi.symm
          subst hR
          have hP : pairsOf ([false]) = (false, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false])) .Q false false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: ([])) .Q false false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false])) .Q false false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hR := inc_eq_rf (0) R ([false] ++ (Z2)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([false, false] ++ (Z2))) .Q false false 0 p d = some (i, b, δ) := hw
            rw [mp_1h5_01_a] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1h5_01 Z2 lv vv
          · skip
            rcases Z2 with _ | ⟨y, Z3⟩
            · try simp only [List.append_nil] at *
              have hR := inc_eq_rf (0) R ([true]) hXi.symm
              subst hR
              have hP : pairsOf ([false, true]) = (false, true) :: ([]) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, true])) .Q false false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ([])) .Q false false (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, true])) .Q false false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hR := inc_eq_rf (0) R ([true, false] ++ (Z3)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf ([false, true, false] ++ (Z3))) .Q false false 0 p d = some (i, b, δ) := hw
                rw [mp_1h5_011_a] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1h5_011 Z3 lv vv
              · skip
                have hR := inc_eq_rf (0) R ([true, true] ++ (Z3)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf ([false, true, true] ++ (Z3))) .Q false false 0 p d = some (i, b, δ) := hw
                rw [mp_1h5_111_a] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1h5_111 Z3 lv vv
    · skip
      rcases hXr with rfl | ⟨Z4, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (1) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf ([true]) = (true, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true])) .Q false false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, false) :: ([])) .Q false false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true])) .Q false false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z4 with _ | ⟨y, Z5⟩
        · try simp only [List.append_nil] at *
          have hR := inc_eq_rf (1) R ([]) hXi.symm
          subst hR
          have hP : pairsOf ([true, false]) = (true, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, false])) .Q false false 0 p d = none := by
            rw [hP]
            calc walkAux ((true, false) :: ([])) .Q false false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, false])) .Q false false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hR := inc_eq_rf (1) R ([false] ++ (Z5)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true, false, false] ++ (Z5))) .Q false false 0 p d = some (i, b, δ) := hw
            rw [mp_1h5_010_a] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 32 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 32 = 2 ^ (7 * p + 5) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1h5_010 Z5 lv vv hg
          · skip
            have hR := inc_eq_rf (1) R ([true] ++ (Z5)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true, false, true] ++ (Z5))) .Q false false 0 p d = some (i, b, δ) := hw
            rw [mp_1h5_110_a] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 32 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 32 = 2 ^ (7 * p + 5) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1h5_110 Z5 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 2 ∨ t = 2 * r + 3 := ⟨(t - 2) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z6, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (2 * r + 2) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf (rf (2 * r + 2) true) = (true, true) :: (rf r (true, true) ++ ([])) := by
          rw [show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf (rf (2 * r + 2) true)) .Q false false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: (rf r (true, true) ++ ([]))) .Q false false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ([])) .Q false false (0 + 1) (p) (d) := rfl
              _ = walkAux ([]) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf (rf (2 * r + 2) true)) .Q false false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z6 with _ | ⟨y, Z7⟩
        · try simp only [List.append_nil] at *
          have hR := inc_eq_rf (2 * r + 2) R ([]) hXi.symm
          subst hR
          have hP : pairsOf (rf (2 * r + 2) true ++ ([false])) = (true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))) := by
            rw [show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false]))) .Q false false 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))) .Q false false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .Q false false (0 + 1) (p) (d) := rfl
                _ = walkAux ((false, false) :: ([])) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false]))) .Q false false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hR := inc_eq_rf (2 * r + 2) R ([false] ++ (Z7)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, false] ++ (Z7)))) .Q false false 0 p d = some (i, b, δ) := hw
            rw [mp_1h5_e_a] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 3) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 128 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 128 = 2 ^ (7 * p + 2 * r + 7) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 3) = 2 ^ (2 * r) * 8 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1h5_e r Z7 lv vv hg
          · skip
            rcases Z7 with _ | ⟨y, Z8⟩
            · try simp only [List.append_nil] at *
              have hR := inc_eq_rf (2 * r + 2) R ([true]) hXi.symm
              subst hR
              have hP : pairsOf (rf (2 * r + 2) true ++ ([false, true])) = (true, true) :: (rf r (true, true) ++ ((false, true) :: ([]))) := by
                rw [show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, true]))) .Q false false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([])))) .Q false false (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: ([]))) .Q false false (0 + 1) (p) (d) := rfl
                    _ = walkAux ((false, true) :: ([])) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, true]))) .Q false false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hR := inc_eq_rf (2 * r + 2) R ([true, false] ++ (Z8)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, true, false] ++ (Z8)))) .Q false false 0 p d = some (i, b, δ) := hw
                rw [mp_1h5_e0_a] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 3) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 128 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 128 = 2 ^ (7 * p + 2 * r + 7) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 3) = 2 ^ (2 * r) * 8 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1h5_e0 r Z8 lv vv hg
              · skip
                have hR := inc_eq_rf (2 * r + 2) R ([true, true] ++ (Z8)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, true, true] ++ (Z8)))) .Q false false 0 p d = some (i, b, δ) := hw
                rw [mp_1h5_e1_a] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 3) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 128 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 128 = 2 ^ (7 * p + 2 * r + 7) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 3) = 2 ^ (2 * r) * 8 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1h5_e1 r Z8 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z9, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (2 * r + 3) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf (rf (2 * r + 3) true) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))) := by
          rw [show rf (2 * r + 3) true = rf 2 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 2 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf (rf (2 * r + 3) true)) .Q false false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) .Q false false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p) (d) := rfl
              _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf (rf (2 * r + 3) true)) .Q false false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z9 with _ | ⟨y, Z10⟩
        · try simp only [List.append_nil] at *
          have hR := inc_eq_rf (2 * r + 3) R ([]) hXi.symm
          subst hR
          have hP : pairsOf (rf (2 * r + 3) true ++ ([false])) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))) := by
            rw [show rf (2 * r + 3) true = rf 2 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 2 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf (rf (2 * r + 3) true ++ ([false]))) .Q false false 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) .Q false false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p) (d) := rfl
                _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf (rf (2 * r + 3) true ++ ([false]))) .Q false false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hR := inc_eq_rf (2 * r + 3) R ([false] ++ (Z10)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf (rf (2 * r + 3) true ++ ([false, false] ++ (Z10)))) .Q false false 0 p d = some (i, b, δ) := hw
            rw [mp_1h5_o0_a] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 128 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 128 = 2 ^ (7 * p + 2 * r + 7) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1h5_o0 r Z10 lv vv hg
          · skip
            have hR := inc_eq_rf (2 * r + 3) R ([true] ++ (Z10)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf (rf (2 * r + 3) true ++ ([false, true] ++ (Z10)))) .Q false false 0 p d = some (i, b, δ) := hw
            rw [mp_1h5_o1_a] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 128 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 128 = 2 ^ (7 * p + 2 * r + 7) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1h5_o1 r Z10 lv vv hg

theorem cover_b (n lv vv : Nat) (X : List Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv + 1 = n + 5 * p) (hD : 16 * D = d + 32)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (X).length)
    (hw : walkAux (pairsOf (X)) .Q true true 0 p d = some (i, b, δ)) :
    stepW [true, false, false] true X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_F X
  rcases (by omega : t < 2 ∨ 2 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([]) = [] := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([])) .Q true true 0 p d = none := by
          rw [hP]
          calc walkAux ([]) .Q true true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([])) .Q true true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true]) = (true, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true])) .Q true true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, false) :: ([])) .Q true true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true])) .Q true true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, false] ++ (Z2))) .Q true true 0 p d = some (i, b, δ) := hw
            rw [mp_001h7_01_b] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_001h7_01 Z2 lv vv
          · skip
            rcases Z2 with _ | ⟨y, Z3⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true, true]) = (true, true) :: ([]) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true])) .Q true true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ([])) .Q true true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true])) .Q true true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true, true, false] ++ (Z3))) .Q true true 0 p d = some (i, b, δ) := hw
                rw [mp_001h7_011_b] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_001h7_011 Z3 lv vv
              · skip
                have hw' : walkAux (pairsOf ([true, true, true] ++ (Z3))) .Q true true 0 p d = some (i, b, δ) := hw
                rw [mp_001h7_111_b] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_001h7_111 Z3 lv vv
    · skip
      rcases hXr with rfl | ⟨Z4, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false])) .Q true true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .Q true true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false])) .Q true true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z4 with _ | ⟨y, Z5⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true]) = (false, true) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true])) .Q true true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ([])) .Q true true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true])) .Q true true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, false] ++ (Z5))) .Q true true 0 p d = some (i, b, δ) := hw
            rw [mp_001h7_010_b] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_001h7_010 Z5 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([false, true, true] ++ (Z5))) .Q true true 0 p d = some (i, b, δ) := hw
            rw [mp_001h7_110_b] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_001h7_110 Z5 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 2 ∨ t = 2 * r + 3 := ⟨(t - 2) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z6, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf (rf (2 * r + 2) false) = (false, false) :: (rf r (false, false) ++ ([])) := by
          rw [show rf (2 * r + 2) false = rf 2 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 2 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf (rf (2 * r + 2) false)) .Q true true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: (rf r (false, false) ++ ([]))) .Q true true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ([])) .Q true true (0 + 1) (p) (d) := rfl
              _ = walkAux ([]) .Q true true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf (rf (2 * r + 2) false)) .Q true true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z6 with _ | ⟨y, Z7⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf (rf (2 * r + 2) false ++ ([true])) = (false, false) :: (rf r (false, false) ++ ((true, false) :: ([]))) := by
            rw [show rf (2 * r + 2) false = rf 2 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 2 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true]))) .Q true true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([])))) .Q true true (0) (p) (d)
                _ = walkAux (rf r (false, false) ++ ((true, false) :: ([]))) .Q true true (0 + 1) (p) (d) := rfl
                _ = walkAux ((true, false) :: ([])) .Q true true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true]))) .Q true true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true, false] ++ (Z7)))) .Q true true 0 p d = some (i, b, δ) := hw
            rw [mp_001h7_e_b] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 3) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 3) = 2 ^ (2 * r) * 8 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_001h7_e r Z7 lv vv hg
          · skip
            rcases Z7 with _ | ⟨y, Z8⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf (rf (2 * r + 2) false ++ ([true, true])) = (false, false) :: (rf r (false, false) ++ ((true, true) :: ([]))) := by
                rw [show rf (2 * r + 2) false = rf 2 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 2 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true, true]))) .Q true true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: (rf r (false, false) ++ ((true, true) :: ([])))) .Q true true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, true) :: ([]))) .Q true true (0 + 1) (p) (d) := rfl
                    _ = walkAux ((true, true) :: ([])) .Q true true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true, true]))) .Q true true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true, true, false] ++ (Z8)))) .Q true true 0 p d = some (i, b, δ) := hw
                rw [mp_001h7_e0_b] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 3) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 3) = 2 ^ (2 * r) * 8 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_001h7_e0 r Z8 lv vv hg
              · skip
                have hw' : walkAux (pairsOf (rf (2 * r + 2) false ++ ([true, true, true] ++ (Z8)))) .Q true true 0 p d = some (i, b, δ) := hw
                rw [mp_001h7_e1_b] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 3) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 3) = 2 ^ (2 * r) * 8 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_001h7_e1 r Z8 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z9, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf (rf (2 * r + 3) false) = (false, false) :: (rf r (false, false) ++ ((false, false) :: ([]))) := by
          rw [show rf (2 * r + 3) false = rf 2 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 2 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf (rf (2 * r + 3) false)) .Q true true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, false) :: ([])))) .Q true true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ((false, false) :: ([]))) .Q true true (0 + 1) (p) (d) := rfl
              _ = walkAux ((false, false) :: ([])) .Q true true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf (rf (2 * r + 3) false)) .Q true true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z9 with _ | ⟨y, Z10⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf (rf (2 * r + 3) false ++ ([true])) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ([]))) := by
            rw [show rf (2 * r + 3) false = rf 2 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 2 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf (rf (2 * r + 3) false ++ ([true]))) .Q true true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ([])))) .Q true true (0) (p) (d)
                _ = walkAux (rf r (false, false) ++ ((false, true) :: ([]))) .Q true true (0 + 1) (p) (d) := rfl
                _ = walkAux ((false, true) :: ([])) .Q true true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf (rf (2 * r + 3) false ++ ([true]))) .Q true true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf (rf (2 * r + 3) false ++ ([true, false] ++ (Z10)))) .Q true true 0 p d = some (i, b, δ) := hw
            rw [mp_001h7_o0_b] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_001h7_o0 r Z10 lv vv hg
          · skip
            have hw' : walkAux (pairsOf (rf (2 * r + 3) false ++ ([true, true] ++ (Z10)))) .Q true true 0 p d = some (i, b, δ) := hw
            rw [mp_001h7_o1_b] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_001h7_o1 r Z10 lv vv hg

theorem cover_c00 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 14)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (false :: X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (false :: X).length)
    (hw : walkAux (pairsOf (false :: X)) .O flag false 0 p d = some (i, b, δ)) :
    stepW [true, false, false, true] false X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_T X
  rcases (by omega : t < 4 ∨ 4 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, false]) = (false, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: ([])) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, false, false] ++ (Z2))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_00_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h5_00 Z2 lv vv
          · skip
            have hw' : walkAux (pairsOf ([false, false, true] ++ (Z2))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_10_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h5_10 Z2 lv vv
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, true]) = (false, true) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ([])) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z3 with _ | ⟨y, Z4⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true, false]) = (false, true) :: ((false, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((false, false) :: ([]))) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, false, false] ++ (Z4))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_001_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h5_001 Z4 lv vv
          · skip
            rcases Z4 with _ | ⟨y, Z5⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false, true, false, true]) = (false, true) :: ((false, true) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, true, false, true])) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ((false, true) :: ([]))) .O flag false (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, true, false, true])) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false, true, false, true, false] ++ (Z5))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_0101_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h5_0101 Z5 lv vv
              · skip
                have hw' : walkAux (pairsOf ([false, true, false, true, true] ++ (Z5))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_1101_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h5_1101 Z5 lv vv
    · skip
      rcases hXr with rfl | ⟨Z6, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, true, true]) = (false, true) :: ((true, false) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, true, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, false) :: ([]))) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, true, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z6 with _ | ⟨y, Z7⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true, true, false]) = (false, true) :: ((true, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true, true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, false) :: ([]))) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, true, false, false] ++ (Z7))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_0011_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_0011 Z7 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([false, true, true, false, true] ++ (Z7))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_1011_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_1011 Z7 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z8, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, true, true, true]) = (false, true) :: ((true, true) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, true, true, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, true) :: ([]))) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, true, true, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z8 with _ | ⟨y, Z9⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true, true, true, false]) = (false, true) :: ((true, true) :: ((false, false) :: ([]))) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true, true, true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, true) :: ((false, false) :: ([])))) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true, true, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, true, true, false, false] ++ (Z9))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_00111_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_00111 Z9 lv vv hg
          · skip
            rcases Z9 with _ | ⟨y, Z10⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false, true, true, true, false, true]) = (false, true) :: ((true, true) :: ((false, true) :: ([]))) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, true, true, true, false, true])) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ((true, true) :: ((false, true) :: ([])))) .O flag false (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, true, true, true, false, true])) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false, true, true, true, false, true, false] ++ (Z10))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_010111_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_010111 Z10 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([false, true, true, true, false, true, true] ++ (Z10))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_110111_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_110111 Z10 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 4 ∨ t = 2 * r + 5 := ⟨(t - 4) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z11, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 4) true)) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
          rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true))) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true))) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z11 with _ | ⟨y, Z12⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false]))) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
            rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Z12))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_e0_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_e0 r Z12 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Z12))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_e1_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_e1 r Z12 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z13, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 5) true)) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([])))) := by
          rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true))) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([]))))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ([])) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ([]) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true))) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z13 with _ | ⟨y, Z14⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false]))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))))) := by
            rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))))) .O flag false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((false, false) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Z14))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_oo_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 1) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_oo r Z14 lv vv hg
          · skip
            rcases Z14 with _ | ⟨y, Z15⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true]))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([]))))) := by
                rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([])))))) .O flag false (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                    _ = walkAux ((false, true) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Z15))))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_o0_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_o0 r Z15 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Z15))))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_o1_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_o1 r Z15 lv vv hg

theorem cover_c01 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 14)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (true :: X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (true :: X).length)
    (hw : walkAux (pairsOf (true :: X)) .O flag true 0 p d = some (i, b, δ)) :
    stepW [true, false, false, true] false X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_T X
  rcases (by omega : t < 4 ∨ 4 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true]) = (true, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, false) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, false]) = (true, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, false) :: ([])) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, false, false] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_00_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h5_00 Z2 lv vv
          · skip
            have hw' : walkAux (pairsOf ([true, false, true] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_10_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h5_10 Z2 lv vv
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true, true]) = (true, true) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z3 with _ | ⟨y, Z4⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, true, false]) = (true, true) :: ((false, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((false, false) :: ([]))) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, true, false, false] ++ (Z4))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_001_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h5_001 Z4 lv vv
          · skip
            rcases Z4 with _ | ⟨y, Z5⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true, true, false, true]) = (true, true) :: ((false, true) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, false, true])) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((false, true) :: ([]))) .O flag true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, false, true])) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true, true, false, true, false] ++ (Z5))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_0101_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h5_0101 Z5 lv vv
              · skip
                have hw' : walkAux (pairsOf ([true, true, false, true, true] ++ (Z5))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_1101_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h5_1101 Z5 lv vv
    · skip
      rcases hXr with rfl | ⟨Z6, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true, true, true]) = (true, true) :: ((true, false) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true, true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true, true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z6 with _ | ⟨y, Z7⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, true, true, false]) = (true, true) :: ((true, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, true, true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, true, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, true, true, false, false] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_0011_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_0011 Z7 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([true, true, true, false, true] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_1011_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_1011 Z7 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z8, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true, true, true, true]) = (true, true) :: ((true, true) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true, true, true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: ([]))) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true, true, true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z8 with _ | ⟨y, Z9⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, true, true, true, false]) = (true, true) :: ((true, true) :: ((false, false) :: ([]))) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, true, true, true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, true) :: ((false, false) :: ([])))) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, true, true, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, true, true, true, false, false] ++ (Z9))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_00111_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_00111 Z9 lv vv hg
          · skip
            rcases Z9 with _ | ⟨y, Z10⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true, true, true, true, false, true]) = (true, true) :: ((true, true) :: ((false, true) :: ([]))) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, true, true, false, true])) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: ((false, true) :: ([])))) .O flag true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, true, true, false, true])) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true, true, true, true, false, true, false] ++ (Z10))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_010111_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_010111 Z10 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([true, true, true, true, false, true, true] ++ (Z10))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_110111_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_110111 Z10 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 4 ∨ t = 2 * r + 5 := ⟨(t - 4) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z11, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true] ++ (rf (2 * r + 4) true)) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
          rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z11 with _ | ⟨y, Z12⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false]))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
            rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Z12))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_e0_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_e0 r Z12 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Z12))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_e1_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_e1 r Z12 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z13, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true] ++ (rf (2 * r + 5) true)) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([])))) := by
          rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([]))))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ([])) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ([]) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z13 with _ | ⟨y, Z14⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false]))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))))) := by
            rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))))) .O flag true (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((false, false) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Z14))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h5_oo_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 1) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h5_oo r Z14 lv vv hg
          · skip
            rcases Z14 with _ | ⟨y, Z15⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true]))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([]))))) := by
                rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([])))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                    _ = walkAux ((false, true) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Z15))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_o0_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_o0 r Z15 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Z15))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h5_o1_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h5_o1 r Z15 lv vv hg

theorem cover_c10 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (false :: X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (false :: X).length)
    (hw : walkAux (pairsOf (false :: X)) .O flag false 0 p d = some (i, b, δ)) :
    stepW [true, false, false, true] true X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_T X
  rcases (by omega : t < 4 ∨ 4 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, false]) = (false, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: ([])) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, false, false] ++ (Z2))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_00_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h7_00 Z2 lv vv
          · skip
            have hw' : walkAux (pairsOf ([false, false, true] ++ (Z2))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_10_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h7_10 Z2 lv vv
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, true]) = (false, true) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ([])) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z3 with _ | ⟨y, Z4⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true, false]) = (false, true) :: ((false, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((false, false) :: ([]))) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, false, false] ++ (Z4))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_001_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h7_001 Z4 lv vv
          · skip
            rcases Z4 with _ | ⟨y, Z5⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false, true, false, true]) = (false, true) :: ((false, true) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, true, false, true])) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ((false, true) :: ([]))) .O flag false (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, true, false, true])) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false, true, false, true, false] ++ (Z5))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_0101_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h7_0101 Z5 lv vv
              · skip
                have hw' : walkAux (pairsOf ([false, true, false, true, true] ++ (Z5))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_1101_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h7_1101 Z5 lv vv
    · skip
      rcases hXr with rfl | ⟨Z6, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, true, true]) = (false, true) :: ((true, false) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, true, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, false) :: ([]))) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, true, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z6 with _ | ⟨y, Z7⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true, true, false]) = (false, true) :: ((true, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true, true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, false) :: ([]))) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, true, false, false] ++ (Z7))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_0011_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_0011 Z7 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([false, true, true, false, true] ++ (Z7))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_1011_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_1011 Z7 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z8, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, true, true, true]) = (false, true) :: ((true, true) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, true, true, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, true) :: ([]))) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, true, true, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z8 with _ | ⟨y, Z9⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true, true, true, false]) = (false, true) :: ((true, true) :: ((false, false) :: ([]))) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true, true, true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, true) :: ((false, false) :: ([])))) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true, true, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, true, true, false, false] ++ (Z9))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_00111_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_00111 Z9 lv vv hg
          · skip
            rcases Z9 with _ | ⟨y, Z10⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false, true, true, true, false, true]) = (false, true) :: ((true, true) :: ((false, true) :: ([]))) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, true, true, true, false, true])) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ((true, true) :: ((false, true) :: ([])))) .O flag false (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, true, true, true, false, true])) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false, true, true, true, false, true, false] ++ (Z10))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_010111_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_010111 Z10 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([false, true, true, true, false, true, true] ++ (Z10))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_110111_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_110111 Z10 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 4 ∨ t = 2 * r + 5 := ⟨(t - 4) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z11, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 4) true)) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
          rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true))) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true))) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z11 with _ | ⟨y, Z12⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false]))) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
            rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Z12))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_e0_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_e0 r Z12 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Z12))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_e1_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_e1 r Z12 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z13, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 5) true)) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([])))) := by
          rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true))) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([]))))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ([])) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ([]) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true))) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z13 with _ | ⟨y, Z14⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false]))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))))) := by
            rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))))) .O flag false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((false, false) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Z14))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_oo_c0] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 1) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_oo r Z14 lv vv hg
          · skip
            rcases Z14 with _ | ⟨y, Z15⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true]))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([]))))) := by
                rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([])))))) .O flag false (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                    _ = walkAux ((false, true) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Z15))))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_o0_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_o0 r Z15 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Z15))))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_o1_c0] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_o1 r Z15 lv vv hg

theorem cover_c11 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (true :: X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (true :: X).length)
    (hw : walkAux (pairsOf (true :: X)) .O flag true 0 p d = some (i, b, δ)) :
    stepW [true, false, false, true] true X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_T X
  rcases (by omega : t < 4 ∨ 4 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true]) = (true, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, false) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, false]) = (true, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, false) :: ([])) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, false, false] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_00_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h7_00 Z2 lv vv
          · skip
            have hw' : walkAux (pairsOf ([true, false, true] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_10_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h7_10 Z2 lv vv
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true, true]) = (true, true) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z3 with _ | ⟨y, Z4⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, true, false]) = (true, true) :: ((false, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((false, false) :: ([]))) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, true, false, false] ++ (Z4))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_001_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            exact fire_1001h7_001 Z4 lv vv
          · skip
            rcases Z4 with _ | ⟨y, Z5⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true, true, false, true]) = (true, true) :: ((false, true) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, false, true])) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((false, true) :: ([]))) .O flag true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, false, true])) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true, true, false, true, false] ++ (Z5))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_0101_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h7_0101 Z5 lv vv
              · skip
                have hw' : walkAux (pairsOf ([true, true, false, true, true] ++ (Z5))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_1101_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                exact fire_1001h7_1101 Z5 lv vv
    · skip
      rcases hXr with rfl | ⟨Z6, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true, true, true]) = (true, true) :: ((true, false) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true, true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true, true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z6 with _ | ⟨y, Z7⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, true, true, false]) = (true, true) :: ((true, false) :: ([])) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, true, true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, true, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, true, true, false, false] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_0011_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_0011 Z7 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([true, true, true, false, true] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_1011_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_1011 Z7 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z8, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true, true, true, true]) = (true, true) :: ((true, true) :: ([])) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true, true, true])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: ([]))) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true, true, true])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z8 with _ | ⟨y, Z9⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true, true, true, true, false]) = (true, true) :: ((true, true) :: ((false, false) :: ([]))) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, true, true, true, false])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, true) :: ((false, false) :: ([])))) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, true, true, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true, true, true, true, false, false] ++ (Z9))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_00111_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 1 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_00111 Z9 lv vv hg
          · skip
            rcases Z9 with _ | ⟨y, Z10⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true, true, true, true, false, true]) = (true, true) :: ((true, true) :: ((false, true) :: ([]))) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, true, true, false, true])) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: ((false, true) :: ([])))) .O flag true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, true, true, false, true])) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true, true, true, true, false, true, false] ++ (Z10))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_010111_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_010111 Z10 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([true, true, true, true, false, true, true] ++ (Z10))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_110111_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 1 ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 1024 = 2 ^ (7 * p + 10) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_110111 Z10 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 4 ∨ t = 2 * r + 5 := ⟨(t - 4) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z11, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true] ++ (rf (2 * r + 4) true)) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
          rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z11 with _ | ⟨y, Z12⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false]))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) := by
            rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((true, false) :: ([])) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false])))) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Z12))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_e0_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_e0 r Z12 lv vv hg
          · skip
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Z12))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_e1_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 0) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 0) = 2 ^ (2 * r) * 1 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_e1 r Z12 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z13, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([true] ++ (rf (2 * r + 5) true)) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([])))) := by
          rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([]))))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ([])) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
              _ = walkAux ([]) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z13 with _ | ⟨y, Z14⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false]))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))))) := by
            rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))))) .O flag true (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                _ = walkAux ((false, false) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false])))) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Z14))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_1001h7_oo_c1] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 1) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_1001h7_oo r Z14 lv vv hg
          · skip
            rcases Z14 with _ | ⟨y, Z15⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true]))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([]))))) := by
                rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: ([])))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: ([]))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
                    _ = walkAux ((false, true) :: ([])) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true])))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Z15))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_o0_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_o0 r Z15 lv vv hg
              · skip
                have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Z15))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_1001h7_o1_c1] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 1) ≤ vv := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 4096 = 2 ^ (7 * p + 2 * r + 12) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_add] <;> rfl
                  omega
                exact fire_1001h7_o1 r Z15 lv vv hg

theorem cover_d0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 10)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (false :: X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (false :: X).length)
    (hw : walkAux (pairsOf (false :: X)) .O flag true 0 p d = some (i, b, δ)) :
    stepW [true, false, false, false] false X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_F X
  rcases (by omega : t < 2 ∨ 2 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true]) = (false, true) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ([])) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, false] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h5_01_v0_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ (vv / 2) := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
            · exact fire_0001h5_01_v0 Z2 lv vv hg hp (by omega)
            · exact fire_0001h5_01_v1 Z2 lv vv hg hp (by omega)
          · skip
            have hw' : walkAux (pairsOf ([false, true, true] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h5_11_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 4 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h5_11 Z2 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, false])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, false])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        obtain ⟨w4, Y5, rfl, hY5⟩ := lead_split_T Z3
        rcases (by omega : w4 = 0 ∨ 1 ≤ w4) with hw4 | hw4
        · subst hw4
          rcases hY5 with rfl | ⟨Z6, rfl⟩
          · simp only [List.replicate_zero, List.nil_append] at *
            have hP : pairsOf ([false, false, true]) = (false, false) :: ((true, false) :: ([])) := by
              simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
            have hz : walkAux (pairsOf ([false, false, true])) .O flag true 0 p d = none := by
              rw [hP]
              calc walkAux ((false, false) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
                  _ = none := rfl
            have hw' : walkAux (pairsOf ([false, false, true])) .O flag true 0 p d = some (i, b, δ) := hw
            rw [hz] at hw'
            cases hw'
          · simp only [List.replicate_zero, List.nil_append] at *
            rcases Z6 with _ | ⟨y, Z7⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false, false, true, false]) = (false, false) :: ((true, false) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, false, true, false])) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, false, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false, false, true, false, false] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h5_0010_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 8 ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h5_0010_v0 Z7 lv vv hg hp (by omega)
                · exact fire_0001h5_0010_v1 Z7 lv vv hg hp (by omega)
              · skip
                have hw' : walkAux (pairsOf ([false, false, true, false, true] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h5_1010_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 8 ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h5_1010_v0 Z7 lv vv hg hp (by omega)
                · exact fire_0001h5_1010_v1 Z7 lv vv hg hp (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, w4 = s + 1 := ⟨w4 - 1, by omega⟩
          rcases hY5 with rfl | ⟨Z8, rfl⟩
          · obtain ⟨q9, rfl | rfl⟩ : ∃ q9, s = 2 * q9 ∨ s = 2 * q9 + 1 := ⟨s / 2, by omega⟩
            · have e : rf (2 * q9 + 1) true = rf (2 * q9 + 1) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false, false, true] ++ (rf (2 * q9 + 1) true)) = (false, false) :: ((true, true) :: (rf q9 (true, true) ++ ([]))) := by
                rw [show rf (2 * q9 + 1) true = rf 1 true ++ (rf (2 * q9) true ++ rf 0 true) from rf_split3 q9 1 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 1) true))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((true, true) :: (rf q9 (true, true) ++ ([])))) .O flag true (0) (p) (d)
                    _ = walkAux (rf q9 (true, true) ++ ([])) .Q false false (0) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := rfl
                    _ = walkAux ([]) .Q false false (0 + q9) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 1) true))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · have e : rf (2 * q9 + 1 + 1) true = rf (2 * q9 + 2) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false, false, true] ++ (rf (2 * q9 + 2) true)) = (false, false) :: ((true, true) :: (rf q9 (true, true) ++ ((true, false) :: ([])))) := by
                rw [show rf (2 * q9 + 2) true = rf 1 true ++ (rf (2 * q9) true ++ rf 1 true) from rf_split3 q9 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 2) true))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((true, true) :: (rf q9 (true, true) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf q9 (true, true) ++ ((true, false) :: ([]))) .Q false false (0) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := rfl
                    _ = walkAux ((true, false) :: ([])) .Q false false (0 + q9) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 2) true))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
          · skip
            have hw' : walkAux (pairsOf ([false, false, true, true] ++ (rf (s) true ++ ([false] ++ (Z8))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h5_c1_d] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 16 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h5_c1 s Z8 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 2 ∨ t = 2 * r + 3 := ⟨(t - 2) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z10, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 2) false)) = (false, false) :: (rf r (false, false) ++ ((false, false) :: ([]))) := by
          rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, false) :: ([])))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ((false, false) :: ([]))) .O flag true (0 + 1) (p) (d) := rfl
              _ = walkAux ((false, false) :: ([])) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z10 with _ | ⟨y, Z11⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true]))) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ([]))) := by
            rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true])))) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ([])))) .O flag true (0) (p) (d)
                _ = walkAux (rf r (false, false) ++ ((false, true) :: ([]))) .O flag true (0 + 1) (p) (d) := rfl
                _ = walkAux ((false, true) :: ([])) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true])))) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, false] ++ (Z11))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h5_z0_v0_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ (vv / 2) := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
            · exact fire_0001h5_z0_v0 r Z11 lv vv hg hp (by omega)
            · exact fire_0001h5_z0_v1 r Z11 lv vv hg hp (by omega)
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, true] ++ (Z11))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h5_z1_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 5) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h5_z1 r Z11 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z12, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 3) false)) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ([]))) := by
          rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ([])))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ([])) .O flag true (0 + 1 + 1) (p) (d) := rfl
              _ = walkAux ([]) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        obtain ⟨w13, Y14, rfl, hY14⟩ := lead_split_T Z12
        rcases (by omega : w13 = 0 ∨ 1 ≤ w13) with hw13 | hw13
        · subst hw13
          rcases hY14 with rfl | ⟨Z15, rfl⟩
          · simp only [List.replicate_zero, List.nil_append] at *
            have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true]))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([])))) := by
              rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
            have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true])))) .O flag true 0 p d = none := by
              rw [hP]
              calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                  _ = walkAux (rf r (false, false) ++ ((true, false) :: ([]))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                  _ = walkAux ((true, false) :: ([])) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                  _ = none := rfl
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true])))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [hz] at hw'
            cases hw'
          · simp only [List.replicate_zero, List.nil_append] at *
            rcases Z15 with _ | ⟨y, Z16⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false]))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([])))) := by
                rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false])))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, false) :: ([]))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((true, false) :: ([])) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false])))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, false] ++ (Z16))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h5_a0_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 5) ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h5_a0_v0 r Z16 lv vv hg hp (by omega)
                · exact fire_0001h5_a0_v1 r Z16 lv vv hg hp (by omega)
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, true] ++ (Z16))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h5_a1_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 5) ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h5_a1_v0 r Z16 lv vv hg hp (by omega)
                · exact fire_0001h5_a1_v1 r Z16 lv vv hg hp (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, w13 = s + 1 := ⟨w13 - 1, by omega⟩
          rcases hY14 with rfl | ⟨Z17, rfl⟩
          · obtain ⟨q18, rfl | rfl⟩ : ∃ q18, s = 2 * q18 ∨ s = 2 * q18 + 1 := ⟨s / 2, by omega⟩
            · have e : rf (2 * q18 + 1) true = rf (2 * q18 + 1) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 1) true)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ([]))))) := by
                rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false, show rf (2 * q18 + 1) true = rf 1 true ++ (rf (2 * q18) true ++ rf 0 true) from rf_split3 q18 1 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 1) true))))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ([])))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ([])))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((true, true) :: (rf q18 (true, true) ++ ([]))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = walkAux (rf q18 (true, true) ++ ([])) .Q false false (0) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := rfl
                    _ = walkAux ([]) .Q false false (0 + q18) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 1) true))))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · have e : rf (2 * q18 + 1 + 1) true = rf (2 * q18 + 2) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 2) true)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([])))))) := by
                rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false, show rf (2 * q18 + 2) true = rf 1 true ++ (rf (2 * q18) true ++ rf 1 true) from rf_split3 q18 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 2) true))))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([]))))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([]))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([])))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = walkAux (rf q18 (true, true) ++ ((true, false) :: ([]))) .Q false false (0) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := rfl
                    _ = walkAux ((true, false) :: ([])) .Q false false (0 + q18) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 2) true))))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, true] ++ (rf (s) true ++ ([false] ++ (Z17))))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h5_c_d] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 6) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 6) = 2 ^ (2 * r) * 64 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h5_c r s Z17 lv vv hg

theorem cover_d1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (false :: X).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (false :: X).length)
    (hw : walkAux (pairsOf (false :: X)) .O flag true 0 p d = some (i, b, δ)) :
    stepW [true, false, false, false] true X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_F X
  rcases (by omega : t < 2 ∨ 2 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false, true]) = (false, true) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false, true])) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, true) :: ([])) .O flag true (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false, true])) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false, true, false] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_01_v0_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ (vv / 2) := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
            · exact fire_0001h7_01_v0 Z2 lv vv hg hp (by omega)
            · exact fire_0001h7_01_v1 Z2 lv vv hg hp (by omega)
          · skip
            have hw' : walkAux (pairsOf ([false, true, true] ++ (Z2))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_11_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 4 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_11 Z2 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false, false]) = (false, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false, false])) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ([])) .O flag true (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false, false])) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        obtain ⟨w4, Y5, rfl, hY5⟩ := lead_split_T Z3
        rcases (by omega : w4 = 0 ∨ 1 ≤ w4) with hw4 | hw4
        · subst hw4
          rcases hY5 with rfl | ⟨Z6, rfl⟩
          · simp only [List.replicate_zero, List.nil_append] at *
            have hP : pairsOf ([false, false, true]) = (false, false) :: ((true, false) :: ([])) := by
              simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
            have hz : walkAux (pairsOf ([false, false, true])) .O flag true 0 p d = none := by
              rw [hP]
              calc walkAux ((false, false) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
                  _ = none := rfl
            have hw' : walkAux (pairsOf ([false, false, true])) .O flag true 0 p d = some (i, b, δ) := hw
            rw [hz] at hw'
            cases hw'
          · simp only [List.replicate_zero, List.nil_append] at *
            rcases Z6 with _ | ⟨y, Z7⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false, false, true, false]) = (false, false) :: ((true, false) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, false, true, false])) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((true, false) :: ([]))) .O flag true (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, false, true, false])) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false, false, true, false, false] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_0010_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 8 ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_0010_v0 Z7 lv vv hg hp (by omega)
                · exact fire_0001h7_0010_v1 Z7 lv vv hg hp (by omega)
              · skip
                have hw' : walkAux (pairsOf ([false, false, true, false, true] ++ (Z7))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_1010_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 8 ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_1010_v0 Z7 lv vv hg hp (by omega)
                · exact fire_0001h7_1010_v1 Z7 lv vv hg hp (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, w4 = s + 1 := ⟨w4 - 1, by omega⟩
          rcases hY5 with rfl | ⟨Z8, rfl⟩
          · obtain ⟨q9, rfl | rfl⟩ : ∃ q9, s = 2 * q9 ∨ s = 2 * q9 + 1 := ⟨s / 2, by omega⟩
            · have e : rf (2 * q9 + 1) true = rf (2 * q9 + 1) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false, false, true] ++ (rf (2 * q9 + 1) true)) = (false, false) :: ((true, true) :: (rf q9 (true, true) ++ ([]))) := by
                rw [show rf (2 * q9 + 1) true = rf 1 true ++ (rf (2 * q9) true ++ rf 0 true) from rf_split3 q9 1 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 1) true))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((true, true) :: (rf q9 (true, true) ++ ([])))) .O flag true (0) (p) (d)
                    _ = walkAux (rf q9 (true, true) ++ ([])) .Q false false (0) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := rfl
                    _ = walkAux ([]) .Q false false (0 + q9) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 1) true))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · have e : rf (2 * q9 + 1 + 1) true = rf (2 * q9 + 2) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false, false, true] ++ (rf (2 * q9 + 2) true)) = (false, false) :: ((true, true) :: (rf q9 (true, true) ++ ((true, false) :: ([])))) := by
                rw [show rf (2 * q9 + 2) true = rf 1 true ++ (rf (2 * q9) true ++ rf 1 true) from rf_split3 q9 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 2) true))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((true, true) :: (rf q9 (true, true) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf q9 (true, true) ++ ((true, false) :: ([]))) .Q false false (0) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := rfl
                    _ = walkAux ((true, false) :: ([])) .Q false false (0 + q9) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false, false, true] ++ (rf (2 * q9 + 2) true))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
          · skip
            have hw' : walkAux (pairsOf ([false, false, true, true] ++ (rf (s) true ++ ([false] ++ (Z8))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_c1_d] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 16 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_c1 s Z8 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 2 ∨ t = 2 * r + 3 := ⟨(t - 2) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z10, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 2) false)) = (false, false) :: (rf r (false, false) ++ ((false, false) :: ([]))) := by
          rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, false) :: ([])))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ((false, false) :: ([]))) .O flag true (0 + 1) (p) (d) := rfl
              _ = walkAux ((false, false) :: ([])) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z10 with _ | ⟨y, Z11⟩
        · try simp only [List.append_nil] at *
          have hP : pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true]))) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ([]))) := by
            rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true])))) .O flag true 0 p d = none := by
            rw [hP]
            calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ([])))) .O flag true (0) (p) (d)
                _ = walkAux (rf r (false, false) ++ ((false, true) :: ([]))) .O flag true (0 + 1) (p) (d) := rfl
                _ = walkAux ((false, true) :: ([])) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true])))) .O flag true 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, false] ++ (Z11))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_z0_v0_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ (vv / 2) := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
            · exact fire_0001h7_z0_v0 r Z11 lv vv hg hp (by omega)
            · exact fire_0001h7_z0_v1 r Z11 lv vv hg hp (by omega)
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, true] ++ (Z11))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_z1_d] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 5) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_z1 r Z11 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z12, rfl⟩
      · try simp only [List.append_nil] at *
        have hP : pairsOf ([false] ++ (rf (2 * r + 3) false)) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ([]))) := by
          rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false))) .O flag true 0 p d = none := by
          rw [hP]
          calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ([])))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ([])) .O flag true (0 + 1 + 1) (p) (d) := rfl
              _ = walkAux ([]) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false))) .O flag true 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        obtain ⟨w13, Y14, rfl, hY14⟩ := lead_split_T Z12
        rcases (by omega : w13 = 0 ∨ 1 ≤ w13) with hw13 | hw13
        · subst hw13
          rcases hY14 with rfl | ⟨Z15, rfl⟩
          · simp only [List.replicate_zero, List.nil_append] at *
            have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true]))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([])))) := by
              rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
            have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true])))) .O flag true 0 p d = none := by
              rw [hP]
              calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                  _ = walkAux (rf r (false, false) ++ ((true, false) :: ([]))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                  _ = walkAux ((true, false) :: ([])) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                  _ = none := rfl
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true])))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [hz] at hw'
            cases hw'
          · simp only [List.replicate_zero, List.nil_append] at *
            rcases Z15 with _ | ⟨y, Z16⟩
            · try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false]))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([])))) := by
                rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false])))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: ([]))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, false) :: ([]))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((true, false) :: ([])) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false])))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, false] ++ (Z16))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_a0_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 5) ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_a0_v0 r Z16 lv vv hg hp (by omega)
                · exact fire_0001h7_a0_v1 r Z16 lv vv hg hp (by omega)
              · skip
                have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, true] ++ (Z16))))) .O flag true 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_a1_v0_d] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 5) ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_a1_v0 r Z16 lv vv hg hp (by omega)
                · exact fire_0001h7_a1_v1 r Z16 lv vv hg hp (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, w13 = s + 1 := ⟨w13 - 1, by omega⟩
          rcases hY14 with rfl | ⟨Z17, rfl⟩
          · obtain ⟨q18, rfl | rfl⟩ : ∃ q18, s = 2 * q18 ∨ s = 2 * q18 + 1 := ⟨s / 2, by omega⟩
            · have e : rf (2 * q18 + 1) true = rf (2 * q18 + 1) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 1) true)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ([]))))) := by
                rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false, show rf (2 * q18 + 1) true = rf 1 true ++ (rf (2 * q18) true ++ rf 0 true) from rf_split3 q18 1 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 1) true))))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ([])))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ([])))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((true, true) :: (rf q18 (true, true) ++ ([]))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = walkAux (rf q18 (true, true) ++ ([])) .Q false false (0) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := rfl
                    _ = walkAux ([]) .Q false false (0 + q18) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 1) true))))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · have e : rf (2 * q18 + 1 + 1) true = rf (2 * q18 + 2) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 2) true)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([])))))) := by
                rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false, show rf (2 * q18 + 2) true = rf 1 true ++ (rf (2 * q18) true ++ rf 1 true) from rf_split3 q18 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 2) true))))) .O flag true 0 p d = none := by
                rw [hP]
                calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([]))))))) .O flag true (0) (p) (d)
                    _ = walkAux (rf r (false, false) ++ ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([]))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((true, true) :: (rf q18 (true, true) ++ ((true, false) :: ([])))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
                    _ = walkAux (rf q18 (true, true) ++ ((true, false) :: ([]))) .Q false false (0) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := rfl
                    _ = walkAux ((true, false) :: ([])) .Q false false (0 + q18) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true] ++ (rf (2 * q18 + 2) true))))) .O flag true 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
          · skip
            have hw' : walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, true] ++ (rf (s) true ++ ([false] ++ (Z17))))))) .O flag true 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_c_d] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 6) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 6) = 2 ^ (2 * r) * 64 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_c r s Z17 lv vv hg

theorem cover_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D i : Nat) (b : Bool) (δ : Nat)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + (true :: R).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + (true :: R).length)
    (hw : walkAux (pairsOf (true :: R)) .O flag false 0 p d = some (i, b, δ)) :
    stepW [true, false, false, false] true X lv vv ≠ none := by
  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_F X
  rcases (by omega : t < 2 ∨ 2 ≤ t) with ht | ht
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · skip
      rcases hXr with rfl | ⟨Z1, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (0) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf ([true]) = (true, false) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, false) :: ([])) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z1 with _ | ⟨y, Z2⟩
        · try simp only [List.append_nil] at *
          have hR := inc_eq_rf (0) R ([]) hXi.symm
          subst hR
          have hP : pairsOf ([true, false]) = (true, false) :: ([]) := by
            simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true, false])) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((true, false) :: ([])) .O flag false (0) (p) (d)
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true, false])) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hR := inc_eq_rf (0) R ([false] ++ (Z2)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true, false, false] ++ (Z2))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_01_v0_e] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ≤ (vv / 2) := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
            · exact fire_0001h7_01_v0 Z2 lv vv hg hp (by omega)
            · exact fire_0001h7_01_v1 Z2 lv vv hg hp (by omega)
          · skip
            have hR := inc_eq_rf (0) R ([true] ++ (Z2)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true, false, true] ++ (Z2))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_11_e] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 4 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 16 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 16 = 2 ^ (7 * p + 4) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_11 Z2 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z3, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (1) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf ([true, true]) = (true, true) :: ([]) := by
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true, true])) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ([])) .O flag false (0) (p) (d)
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true, true])) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        obtain ⟨w4, Y5, rfl, hY5⟩ := lead_split_T Z3
        rcases (by omega : w4 = 0 ∨ 1 ≤ w4) with hw4 | hw4
        · subst hw4
          rcases hY5 with rfl | ⟨Z6, rfl⟩
          · simp only [List.replicate_zero, List.nil_append] at *
            have hR := inc_eq_rf (1) R ([]) hXi.symm
            subst hR
            have hP : pairsOf ([true, true, false]) = (true, true) :: ((false, false) :: ([])) := by
              simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
            have hz : walkAux (pairsOf ([true, true, false])) .O flag false 0 p d = none := by
              rw [hP]
              calc walkAux ((true, true) :: ((false, false) :: ([]))) .O flag false (0) (p) (d)
                  _ = none := rfl
            have hw' : walkAux (pairsOf ([true, true, false])) .O flag false 0 p d = some (i, b, δ) := hw
            rw [hz] at hw'
            cases hw'
          · simp only [List.replicate_zero, List.nil_append] at *
            rcases Z6 with _ | ⟨y, Z7⟩
            · try simp only [List.append_nil] at *
              have hR := inc_eq_rf (1) R ([false]) hXi.symm
              subst hR
              have hP : pairsOf ([true, true, false, false]) = (true, true) :: ((false, false) :: ([])) := by
                simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, false, false])) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((false, false) :: ([]))) .O flag false (0) (p) (d)
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, false, false])) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hR := inc_eq_rf (1) R ([false, false] ++ (Z7)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf ([true, true, false, false, false] ++ (Z7))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_0010_v0_e] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 8 ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_0010_v0 Z7 lv vv hg hp (by omega)
                · exact fire_0001h7_0010_v1 Z7 lv vv hg hp (by omega)
              · skip
                have hR := inc_eq_rf (1) R ([false, true] ++ (Z7)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf ([true, true, false, false, true] ++ (Z7))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_1010_v0_e] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 8 ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_1010_v0 Z7 lv vv hg hp (by omega)
                · exact fire_0001h7_1010_v1 Z7 lv vv hg hp (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, w4 = s + 1 := ⟨w4 - 1, by omega⟩
          rcases hY5 with rfl | ⟨Z8, rfl⟩
          · obtain ⟨q9, rfl | rfl⟩ : ∃ q9, s = 2 * q9 ∨ s = 2 * q9 + 1 := ⟨s / 2, by omega⟩
            · have e : rf (2 * q9 + 1) true = rf (2 * q9 + 1) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hR := inc_eq_rf (1) R (rf (2 * q9 + 1) true) hXi.symm
              subst hR
              have hP : pairsOf ([true, true, false] ++ (rf (2 * q9 + 1) true)) = (true, true) :: ((false, true) :: (rf q9 (true, true) ++ ([]))) := by
                rw [show rf (2 * q9 + 1) true = rf 1 true ++ (rf (2 * q9) true ++ rf 0 true) from rf_split3 q9 1 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, false] ++ (rf (2 * q9 + 1) true))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((false, true) :: (rf q9 (true, true) ++ ([])))) .O flag false (0) (p) (d)
                    _ = walkAux (rf q9 (true, true) ++ ([])) .Q false false (0) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := rfl
                    _ = walkAux ([]) .Q false false (0 + q9) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, false] ++ (rf (2 * q9 + 1) true))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · have e : rf (2 * q9 + 1 + 1) true = rf (2 * q9 + 2) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hR := inc_eq_rf (1) R (rf (2 * q9 + 2) true) hXi.symm
              subst hR
              have hP : pairsOf ([true, true, false] ++ (rf (2 * q9 + 2) true)) = (true, true) :: ((false, true) :: (rf q9 (true, true) ++ ((true, false) :: ([])))) := by
                rw [show rf (2 * q9 + 2) true = rf 1 true ++ (rf (2 * q9) true ++ rf 1 true) from rf_split3 q9 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true, true, false] ++ (rf (2 * q9 + 2) true))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((false, true) :: (rf q9 (true, true) ++ ((true, false) :: ([]))))) .O flag false (0) (p) (d)
                    _ = walkAux (rf q9 (true, true) ++ ((true, false) :: ([]))) .Q false false (0) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := rfl
                    _ = walkAux ((true, false) :: ([])) .Q false false (0 + q9) (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true, true, false] ++ (rf (2 * q9 + 2) true))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
          · skip
            have hR := inc_eq_rf (1) R ([true] ++ (rf (s) true ++ ([false] ++ (Z8)))) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true, true, false, true] ++ (rf (s) true ++ ([false] ++ (Z8))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_c1_e] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 16 ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hM : 2 ^ (7 * p) * 256 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 256 = 2 ^ (7 * p + 8) by rw [Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_c1 s Z8 lv vv hg
  · obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + 2 ∨ t = 2 * r + 3 := ⟨(t - 2) / 2, by omega⟩
    · skip
      rcases hXr with rfl | ⟨Z10, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (2 * r + 2) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf ([true] ++ (rf (2 * r + 2) true)) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))) := by
          rw [show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true))) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .O flag false (0 + 1) (p) (d) := rfl
              _ = walkAux ((true, false) :: ([])) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true))) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        rcases Z10 with _ | ⟨y, Z11⟩
        · try simp only [List.append_nil] at *
          have hR := inc_eq_rf (2 * r + 2) R ([]) hXi.symm
          subst hR
          have hP : pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false]))) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ([]))) := by
            rw [show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
          have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false])))) .O flag false 0 p d = none := by
            rw [hP]
            calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ([])))) .O flag false (0) (p) (d)
                _ = walkAux (rf r (true, true) ++ ((true, false) :: ([]))) .O flag false (0 + 1) (p) (d) := rfl
                _ = walkAux ((true, false) :: ([])) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                _ = none := rfl
          have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false])))) .O flag false 0 p d = some (i, b, δ) := hw
          rw [hz] at hw'
          cases hw'
        · cases y
          · skip
            have hR := inc_eq_rf (2 * r + 2) R ([false] ++ (Z11)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, false] ++ (Z11))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_z0_v0_e] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 4) ≤ (vv / 2) := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 4) = 2 ^ (2 * r) * 16 := by rw [Nat.pow_add] <;> rfl
              omega
            rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
            · exact fire_0001h7_z0_v0 r Z11 lv vv hg hp (by omega)
            · exact fire_0001h7_z0_v1 r Z11 lv vv hg hp (by omega)
          · skip
            have hR := inc_eq_rf (2 * r + 2) R ([true] ++ (Z11)) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, true] ++ (Z11))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_z1_e] at hw'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw'
            obtain ⟨hI, -, -⟩ := hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 5) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 64 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 64 = 2 ^ (7 * p + 2 * r + 6) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_z1 r Z11 lv vv hg
    · skip
      rcases hXr with rfl | ⟨Z12, rfl⟩
      · try simp only [List.append_nil] at *
        have hR := inc_allzero (2 * r + 3) R (by rw [← hXi] <;> simp only [List.append_nil])
        subst hR
        have hP : pairsOf ([true] ++ (rf (2 * r + 3) true)) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ([]))) := by
          rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
        have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true))) .O flag false 0 p d = none := by
          rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ([])))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ([])) .O flag false (0 + 1 + 1) (p) (d) := rfl
              _ = walkAux ([]) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
              _ = none := rfl
        have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true))) .O flag false 0 p d = some (i, b, δ) := hw
        rw [hz] at hw'
        cases hw'
      · skip
        obtain ⟨w13, Y14, rfl, hY14⟩ := lead_split_T Z12
        rcases (by omega : w13 = 0 ∨ 1 ≤ w13) with hw13 | hw13
        · subst hw13
          rcases hY14 with rfl | ⟨Z15, rfl⟩
          · simp only [List.replicate_zero, List.nil_append] at *
            have hR := inc_eq_rf (2 * r + 3) R ([]) hXi.symm
            subst hR
            have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false]))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))) := by
              rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
            have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false])))) .O flag false 0 p d = none := by
              rw [hP]
              calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))))) .O flag false (0) (p) (d)
                  _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .O flag false (0 + 1 + 1) (p) (d) := rfl
                  _ = walkAux ((false, false) :: ([])) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                  _ = none := rfl
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false])))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [hz] at hw'
            cases hw'
          · simp only [List.replicate_zero, List.nil_append] at *
            rcases Z15 with _ | ⟨y, Z16⟩
            · try simp only [List.append_nil] at *
              have hR := inc_eq_rf (2 * r + 3) R ([false]) hXi.symm
              subst hR
              have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false]))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([])))) := by
                rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false])))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: ([]))))) .O flag false (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, false) :: ([]))) .O flag false (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((false, false) :: ([])) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false])))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · cases y
              · skip
                have hR := inc_eq_rf (2 * r + 3) R ([false, false] ++ (Z16)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, false] ++ (Z16))))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_a0_v0_e] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 5) ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_a0_v0 r Z16 lv vv hg hp (by omega)
                · exact fire_0001h7_a0_v1 r Z16 lv vv hg hp (by omega)
              · skip
                have hR := inc_eq_rf (2 * r + 3) R ([false, true] ++ (Z16)) hXi.symm
                subst hR
                have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, true] ++ (Z16))))) .O flag false 0 p d = some (i, b, δ) := hw
                rw [mp_0001h7_a1_v0_e] at hw'
                have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
                simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
                have hg : 2 ^ (2 * r + 5) ≤ (vv / 2) := by
                  have hA := one_le_pow2 (7 * p)
                  have hB := one_le_pow2 (2 * r)
                  have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
                  have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
                  have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                    rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                    exact Nat.pow_le_pow_right (by decide) (by omega)
                  have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
                  have hgg : 2 ^ (2 * r + 5) = 2 ^ (2 * r) * 32 := by rw [Nat.pow_add] <;> rfl
                  omega
                rcases Nat.mod_two_eq_zero_or_one vv with hp | hp
                · exact fire_0001h7_a1_v0 r Z16 lv vv hg hp (by omega)
                · exact fire_0001h7_a1_v1 r Z16 lv vv hg hp (by omega)
        · obtain ⟨s, rfl⟩ : ∃ s, w13 = s + 1 := ⟨w13 - 1, by omega⟩
          rcases hY14 with rfl | ⟨Z17, rfl⟩
          · obtain ⟨q18, rfl | rfl⟩ : ∃ q18, s = 2 * q18 ∨ s = 2 * q18 + 1 := ⟨s / 2, by omega⟩
            · have e : rf (2 * q18 + 1) true = rf (2 * q18 + 1) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hR := inc_eq_rf (2 * r + 3) R (rf (2 * q18 + 1) true) hXi.symm
              subst hR
              have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false] ++ (rf (2 * q18 + 1) true)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (rf q18 (true, true) ++ ([]))))) := by
                rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true, show rf (2 * q18 + 1) true = rf 1 true ++ (rf (2 * q18) true ++ rf 0 true) from rf_split3 q18 1 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false] ++ (rf (2 * q18 + 1) true))))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (rf q18 (true, true) ++ ([])))))) .O flag false (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: (rf q18 (true, true) ++ ([])))) .O flag false (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((false, true) :: (rf q18 (true, true) ++ ([]))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = walkAux (rf q18 (true, true) ++ ([])) .Q false false (0) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := rfl
                    _ = walkAux ([]) .Q false false (0 + q18) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false] ++ (rf (2 * q18 + 1) true))))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
            · have e : rf (2 * q18 + 1 + 1) true = rf (2 * q18 + 2) true := rfl
              rw [e] at *
              try simp only [List.append_nil] at *
              have hR := inc_eq_rf (2 * r + 3) R (rf (2 * q18 + 2) true) hXi.symm
              subst hR
              have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false] ++ (rf (2 * q18 + 2) true)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (rf q18 (true, true) ++ ((true, false) :: ([])))))) := by
                rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true, show rf (2 * q18 + 2) true = rf 1 true ++ (rf (2 * q18) true ++ rf 1 true) from rf_split3 q18 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons, pairsOf_rf0]
              have hz : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false] ++ (rf (2 * q18 + 2) true))))) .O flag false 0 p d = none := by
                rw [hP]
                calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (rf q18 (true, true) ++ ((true, false) :: ([]))))))) .O flag false (0) (p) (d)
                    _ = walkAux (rf r (true, true) ++ ((false, true) :: (rf q18 (true, true) ++ ((true, false) :: ([]))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
                    _ = walkAux ((false, true) :: (rf q18 (true, true) ++ ((true, false) :: ([])))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = walkAux (rf q18 (true, true) ++ ((true, false) :: ([]))) .Q false false (0) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := rfl
                    _ = walkAux ((true, false) :: ([])) .Q false false (0 + q18) (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := walkAux_skip11 _ _ _ _ _ _ _
                    _ = none := rfl
              have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false] ++ (rf (2 * q18 + 2) true))))) .O flag false 0 p d = some (i, b, δ) := hw
              rw [hz] at hw'
              cases hw'
          · skip
            have hR := inc_eq_rf (2 * r + 3) R ([true] ++ (rf (s) true ++ ([false] ++ (Z17)))) hXi.symm
            subst hR
            have hw' : walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, true] ++ (rf (s) true ++ ([false] ++ (Z17))))))) .O flag false 0 p d = some (i, b, δ) := hw
            rw [mp_0001h7_c_e] at hw'
            have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'
            simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hn hi
            have hg : 2 ^ (2 * r + 6) ≤ vv := by
              have hA := one_le_pow2 (7 * p)
              have hB := one_le_pow2 (2 * r)
              have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)
              have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)
              have hM : 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 ≤ 2 ^ lv := by
                rw [show 2 ^ (7 * p) * 2 ^ (2 * r) * 1024 = 2 ^ (7 * p + 2 * r + 10) by rw [Nat.pow_add, Nat.pow_add] <;> rfl]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl
              have hgg : 2 ^ (2 * r + 6) = 2 ^ (2 * r) * 64 := by rw [Nat.pow_add] <;> rfl
              omega
            exact fire_0001h7_c r s Z17 lv vv hg

end H49767

