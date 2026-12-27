import Regular
import GapMoves

/-!
# The way back over a string that stopped a collapse of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written on top of `Regular.lean` and `GapMoves.lean`.  After a stopped collapse the machine builds a new counter in
the gap left of the string K (or I5).  `YT` is what stands right of its packets.  `Ans n L L'`: the tape L left of a
packet answers n packets in the ordinary way and is L' afterwards.  `gap_walk`: with n answers the right end moves
4 n cells.  `normal_return`: if the distance to the string is even, the head comes over it in state D with a word u, for
**every** distance, as long as the left part answers the packets needed for that distance.  `second_sweep`: if it is
odd, the head comes over it in state E right of `0 1 1 1`, and a new sweep begins.  `normal_return_regular`: over a regular left end
nothing has to be assumed.
-/

namespace H60438

open TM

set_option maxRecDepth 8000

/-- One ordinary answer: the packet comes back in D with a word u, whatever is on its right. -/
def Answer (L L' : Tape) : Prop := ∀ R, ∃ s, steps s ⟨L, app pk R, .E⟩ = some ⟨app uL L', R, .D⟩

/-- n ordinary answers, one after the other. -/
inductive Ans : Nat → Tape → Tape → Prop
  | zero (L : Tape) : Ans 0 L L
  | succ {n : Nat} {L L1 L2 : Tape} : Answer L L1 → Ans n L1 L2 → Ans (n + 1) L L2

/-- n blank cells, then R. -/
def gap (n : Nat) (R : Tape) : Tape := rep n [false] R

/-- One packet and its answer move the right end by four cells. -/
theorem gap_step (L L' : Tape) (h : Answer L L') (R : Tape) : ∃ s,
    steps (s + 1) ⟨L, app pk (app YT (gap 4 R)), .E⟩ = some ⟨L', app pk (app YT R), .E⟩ := by
  obtain ⟨s, h1⟩ := h (app YT (gap 4 R))
  have h2 : steps 318 ⟨app uL L', app YT (gap 4 R), .D⟩ = some ⟨L', app pk (app YT R), .E⟩ := tail_step L' R
  exact ⟨s + 317, steps_congr trans (by omega) (steps_seq trans h1 h2)⟩

theorem gap_walk : ∀ (n : Nat) (L L' : Tape), Ans n L L' → ∀ R : Tape, ∃ s,
    steps s ⟨L, app pk (app YT (gap (4 * n) R)), .E⟩ = some ⟨L', app pk (app YT R), .E⟩ := by
  intro n
  induction n with
  | zero => intro L L' h R; cases h; exact ⟨0, rfl⟩
  | succ n ih =>
    intro L L' h R
    cases h with
    | succ h1 h2 =>
      obtain ⟨a, e1⟩ := gap_step _ _ h1 (gap (4 * n) R)
      obtain ⟨b, e2⟩ := ih _ _ h2 R
      have e : gap (4 * (n + 1)) R = gap 4 (gap (4 * n) R) := by
        show rep _ _ _ = rep _ _ (rep _ _ _)
        rw [← rep_add]; congr 1; omega
      rw [e]
      exact ⟨_, steps_seq trans e1 e2⟩

/-- The walk through the gap and the meeting, put together. -/
theorem gap_meet (n r : Nat) (L L1 L' S T : Tape) (q : St) (ha : Ans n L L1) (hl : Answer L1 L')
    (hm : ∃ s, steps s ⟨app uL L', app YT (gap r S), .D⟩ = some ⟨T, R', q⟩) : ∃ s,
    steps s ⟨L, app pk (app YT (gap (4 * n + r) S)), .E⟩ = some ⟨T, R', q⟩ := by
  obtain ⟨a, e1⟩ := gap_walk n L L1 ha (gap r S)
  obtain ⟨b, e2⟩ := hl (app YT (gap r S))
  obtain ⟨c, e3⟩ := hm
  have e : gap (4 * n + r) S = gap (4 * n) (gap r S) := by
    show rep _ _ _ = rep _ _ (rep _ _ _)
    rw [rep_add]
  rw [e]
  exact ⟨_, steps_seq trans (steps_seq trans e1 e2) e3⟩

/-- **The ordinary return, for every distance** 4 n + 0 or 4 n + 2 to the string: `KR` is what the stopped sweep left
of K, `IR` the same for I5, and R is all of the tape to the right. -/
theorem normal_return (n : Nat) (L L1 L' : Tape) (ha : Ans n L L1) (hl : Answer L1 L') (R : Tape) :
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 0) (app KR R))), .E⟩ = some ⟨app Kout0 L', R, .D⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 2) (app KR R))), .E⟩ = some ⟨app Kout2 L', R, .D⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 0) (app IR R))), .E⟩ = some ⟨app Iout0 L', R, .D⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 2) (app IR R))), .E⟩ = some ⟨app Iout2 L', R, .D⟩) :=
  ⟨gap_meet n 0 L L1 L' _ _ _ ha hl ⟨_, meet_K0 L' R⟩, gap_meet n 2 L L1 L' _ _ _ ha hl ⟨_, meet_K2 L' R⟩,
   gap_meet n 0 L L1 L' _ _ _ ha hl ⟨_, meet_I0 L' R⟩, gap_meet n 2 L L1 L' _ _ _ ha hl ⟨_, meet_I2 L' R⟩⟩

/-- **A second sweep, for every odd distance**: the head comes over the string, and over two swept words v of the block
right of it, in state E right of `1 0 1 1 1`. -/
theorem second_sweep (n : Nat) (L L1 L' : Tape) (ha : Ans n L L1) (hl : Answer L1 L') (R : Tape) :
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 1) (app KR (app vR (app vR R))))), .E⟩ = some ⟨app Kout1 L', R, .E⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 3) (app KR (app vR (app vR R))))), .E⟩ = some ⟨app Kout3 L', R, .E⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 1) (app IR (app vR (app vR R))))), .E⟩ = some ⟨app Iout1 L', R, .E⟩) ∧
    (∃ s, steps s ⟨L, app pk (app YT (gap (4 * n + 3) (app IR (app vR (app vR R))))), .E⟩ = some ⟨app Iout3 L', R, .E⟩) :=
  ⟨gap_meet n 1 L L1 L' _ _ _ ha hl ⟨_, meet_K1 L' R⟩, gap_meet n 3 L L1 L' _ _ _ ha hl ⟨_, meet_K3 L' R⟩,
   gap_meet n 1 L L1 L' _ _ _ ha hl ⟨_, meet_I1 L' R⟩, gap_meet n 3 L L1 L' _ _ _ ha hl ⟨_, meet_I3 L' R⟩⟩

/-- A regular left end answers, and is regular again. -/
theorem answer_left : ∀ (j i : Nat), i < 5 → ∃ i' j', i' < 5 ∧ Answer (LE i j) (LE i' j') := by
  intro j
  induction j with
  | zero =>
    intro i hi
    match i, hi with
    | 0, _ => exact ⟨1, 1, by omega, fun R => tip0 R⟩
    | 1, _ => exact ⟨2, 0, by omega, fun R => tip1 R⟩
    | 2, _ => exact ⟨3, 0, by omega, fun R => tip2 R⟩
    | 3, _ => exact ⟨4, 0, by omega, fun R => tip3 R⟩
    | 4, _ => exact ⟨0, 0, by omega, fun R => tip4 R⟩
    | n + 5, h => omega
  | succ j ih =>
    intro i hi
    obtain ⟨i', j', hi', h⟩ := ih i hi
    refine ⟨i', j' + 1, hi', fun R => ?_⟩
    obtain ⟨s, h2⟩ := h (app QY R)
    have h1 : steps _ ⟨app QL (app uL (LE i j)), app pk R, .E⟩ = some ⟨LE i j, app pk (app QY R), .E⟩ := reg_pass (LE i j) R
    have h3 : steps _ ⟨app uL (LE i' j'), app QY R, .D⟩ = some ⟨app uL (app QL (app uL (LE i' j'))), R, .D⟩ :=
      reg_back (app uL (LE i' j')) R
    exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- Any row over a regular left end answers, and is such a row again. -/
theorem answer_regular : ∀ (ls : List (Nat × Nat)), good ls → ∀ (i j : Nat), i < 5 →
    ∃ ls' i' j', good ls' ∧ i' < 5 ∧ Answer (arr ls i j) (arr ls' i' j') := by
  intro ls
  induction ls with
  | nil =>
    intro _ i j hi
    obtain ⟨i', j', hi', h⟩ := answer_left j i hi
    exact ⟨[], i', j', trivial, hi', h⟩
  | cons a r ih =>
    intro hg i j hi
    match a, hg with
    | (0, n + 1), hg =>
      have g : good ((1, n + 1) :: r) := ⟨by omega, by omega, hg.2.2⟩
      exact ⟨_, i, j, g, hi, fun R => ⟨_, by rw [← regL_arr _ g i j]; exact turn0_row n (regL r i j) R⟩⟩
    | (1, n + 1), hg =>
      have g : good ((2, n + 2) :: r) := ⟨by omega, by omega, hg.2.2⟩
      exact ⟨_, i, j, g, hi, fun R => ⟨_, by rw [← regL_arr _ g i j]; exact turn1_row n (regL r i j) R⟩⟩
    | (2, n + 1), hg =>
      have g : good ((3, n + 1) :: r) := ⟨by omega, by omega, hg.2.2⟩
      exact ⟨_, i, j, g, hi, fun R => ⟨_, by rw [← regL_arr _ g i j]; exact turn2_row n (regL r i j) R⟩⟩
    | (3, n + 1), hg =>
      obtain ⟨ls', i', j', hg', hi', h⟩ := ih hg.2.2 i j hi
      have g : good ((0, n + 2) :: ls') := ⟨by omega, by omega, hg'⟩
      refine ⟨_, i', j', g, hi', fun R => ?_⟩
      obtain ⟨s, h2⟩ := h (app phiS (rep (n + 2) vR R))
      rw [← regL_arr ls' hg' i' j'] at h2
      have h1 := pass_row n (arr r i j) R
      rw [← regL_arr r hg.2.2 i j] at h1
      have h3 := back_row (n + 2) (regL ls' i' j') R
      rw [← regL_arr _ g i' j']
      exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩
    | (d + 4, _), hg => exact absurd hg.1 (by omega)
    | (_, 0), hg => exact absurd hg.2.1 (Nat.lt_irrefl 0)

theorem ans_regular : ∀ (n : Nat) (ls : List (Nat × Nat)), good ls → ∀ (i j : Nat), i < 5 →
    ∃ ls' i' j', good ls' ∧ i' < 5 ∧ Ans n (arr ls i j) (arr ls' i' j') := by
  intro n
  induction n with
  | zero => intro ls hg i j hi; exact ⟨ls, i, j, hg, hi, .zero _⟩
  | succ n ih =>
    intro ls hg i j hi
    obtain ⟨l1, i1, j1, g1, h1, a1⟩ := answer_regular ls hg i j hi
    obtain ⟨l2, i2, j2, g2, h2, a2⟩ := ih l1 g1 i1 j1 h1
    exact ⟨l2, i2, j2, g2, h2, .succ a1 a2⟩

/-- **Over a regular left end the return is ordinary for every even distance**, with no assumption left: any row of
markers and blocks, any distance, any tape R beyond the string K. -/
theorem normal_return_regular (n : Nat) (ls : List (Nat × Nat)) (hg : good ls) (i j : Nat) (hi : i < 5) (R : Tape) :
    ∃ ls' i' j', good ls' ∧ i' < 5 ∧
      (∃ s, steps s ⟨arr ls i j, app pk (app YT (gap (4 * n + 0) (app KR R))), .E⟩ = some ⟨app Kout0 (arr ls' i' j'), R, .D⟩) ∧
      (∃ s, steps s ⟨arr ls i j, app pk (app YT (gap (4 * n + 2) (app KR R))), .E⟩ = some ⟨app Kout2 (arr ls' i' j'), R, .D⟩) := by
  obtain ⟨l1, i1, j1, g1, h1, a1⟩ := ans_regular n ls hg i j hi
  obtain ⟨l2, i2, j2, g2, h2, a2⟩ := answer_regular l1 g1 i1 j1 h1
  have h := normal_return n _ _ _ a1 a2 R
  exact ⟨l2, i2, j2, g2, h2, h.1, h.2.1⟩

/-- On blank tape the same right end goes on for ever as long as the left part answers. -/
theorem blank_never_halts (P : Tape → Prop) (h : ∀ L, P L → ∃ L', P L' ∧ Answer L L') (L : Tape) (hL : P L) :
    ¬ Halts trans ⟨L, app pk (app YT blank), .E⟩ := by
  apply never_of_invariant (fun c => ∃ L, P L ∧ c = ⟨L, app pk (app YT blank), .E⟩)
  · rintro c ⟨L, hL, rfl⟩
    obtain ⟨L', hL', a⟩ := h L hL
    obtain ⟨s, e⟩ := gap_step L L' a blank
    have b : gap 4 blank = blank := app_zeros [false, false, false, false] rfl
    rw [b] at e
    exact ⟨s, _, ⟨L', hL', rfl⟩, e⟩
  · exact ⟨L, hL, rfl⟩

#print axioms normal_return
#print axioms second_sweep
#print axioms normal_return_regular
#print axioms blank_never_halts

end H60438
