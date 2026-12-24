import Atm
import AtmFast
import RoundMap
/-! Rounds of 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB that descend through any number of quarter rounds.

A quarter round opens on a first block `a` with second block `3a - 9` over a stack of runs.  When `a = 1 mod 4` it
leaves the same shape one level deeper with `a' = (3a + 5) / 4` (`descend`).  When `a = 3 mod 4` or `a = 0 mod 4`
the descent ends and the whole stack is unwound, each run giving its pairs to the two blocks (`unwind`), so the
round ends with two blocks (`deep_round`).  When `a = 2 mod 4` every run ends in a split and the round ends with one
block more per level (`unwind2`, `deep_round2`).  Every descent ends (`deep_total`), so the rounds of these classes
always end (`round_ends1_c5` and three more).  The depth is arbitrary: this is an induction, not a finite check. -/
namespace H77933
open TM

/-- `a` reaches `a'` by moves of the arithmetic machine. -/
def Reach (a a' : AState) : Prop := ∃ n, iterA n a = some a'

theorem Reach.trans {a b c : AState} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨j, hj⟩ := h1; obtain ⟨k, hk⟩ := h2
  exact ⟨j + k, iterA_chain _ _ _ _ _ hj hk⟩

theorem Reach.one {a b : AState} (h : next a = some b) : Reach a b := ⟨1, iterA_one _ _ h⟩

/-- A stack of even runs: `2j + 2` pairs on a seam for each `j` of the list, over `v + 1` pairs at the left end
(`v` of either parity). -/
def evs : List Nat → Nat → List (Nat × Sep)
  | [], w => [(w + 1, .bot)]
  | j :: r, w => (2 * j + 2, .seam) :: evs r w

/-- The same stack with `d` fewer pairs in its top run (`d` = 1: after a pop above it). -/
def odd1 : List Nat → Nat → List (Nat × Sep)
  | [], w => [(w, .bot)]
  | j :: r, w => (2 * j + 1, .seam) :: evs r w

/-- The same stack with one more pair in its top run: the shape a quarter round opens on. -/
def odd3 : List Nat → Nat → List (Nat × Sep)
  | [], w => [(w + 2, .bot)]
  | j :: r, w => (2 * j + 3, .seam) :: evs r w

/-- What unwinding the stack adds to the first block, and to the second. -/
def ux : List Nat → Nat → Nat
  | [], w => (w + 1) / 2
  | j :: r, w => j + 2 + ux r w
def uy : List Nat → Nat → Nat
  | [], w => 3 * (w / 2) + 3
  | j :: r, w => 3 * j + 3 + uy r w

theorem evs_pop (L : List Nat) (w : Nat) : ∃ n sp S, evs L w = (n + 1, sp) :: S ∧ odd1 L w = (n, sp) :: S := by
  cases L with
  | nil => exact ⟨w, .bot, [], rfl, rfl⟩
  | cons j r => exact ⟨2 * j + 1, .seam, evs r w, rfl, rfl⟩

theorem odd3_pop (L : List Nat) (w : Nat) : ∃ n sp S, odd3 L w = (n + 1, sp) :: S ∧ evs L w = (n, sp) :: S := by
  cases L with
  | nil => exact ⟨w + 1, .bot, [], rfl, rfl⟩
  | cons j r => exact ⟨2 * j + 2, .seam, evs r w, rfl, rfl⟩

/-- Unwinding: with the frame on an odd top run over even runs, every run is used up and the round ends. -/
theorem unwind : ∀ (L : List Nat) (w x y : Nat),
    Reach ⟨odd1 L w, true, [x + 1, y + 1]⟩ ⟨[], false, [x + 1 + ux L w, y + 1 + uy L w]⟩ := by
  intro L
  induction L with
  | nil =>
    intro v x y
    obtain ⟨w, hv | hv⟩ : ∃ w, v = 2 * w ∨ v = 2 * w + 1 := ⟨v / 2, by omega⟩
    · subst hv
      have s0 := pops0 .bot [] [] w 0 x y
      have e : next ⟨[(0, .bot)], true, [x + 1 + w, y + 1 + 3 * w]⟩ =
          some ⟨[], false, [x + 1 + ux [] (2 * w), y + 1 + uy [] (2 * w)]⟩ := by
        have e0 : next ⟨[(0, .bot)], true, [x + w + 1, y + 3 * w + 1]⟩ = some _ := rfl
        have a1 : (⟨[(0, .bot)], true, [x + 1 + w, y + 1 + 3 * w]⟩ : AState) = ⟨[(0, .bot)], true, [x + w + 1, y + 3 * w + 1]⟩ := by
          (try simp) <;> omega
        rw [a1, e0]; simp [ux, uy]; omega
      have a0 : (⟨odd1 [] (2 * w), true, [x + 1, y + 1]⟩ : AState) = ⟨[(0 + 2 * w, .bot)], true, [x + 1, y + 1]⟩ := by
        simp [odd1]
      rw [a0]
      exact Reach.trans ⟨w, s0⟩ (Reach.one e)
    · subst hv
      have s0 := pops0 .bot [] [] w 1 x y
      have e : next ⟨[(1, .bot)], true, [x + 1 + w, y + 1 + 3 * w]⟩ =
          some ⟨[], false, [x + 1 + ux [] (2 * w + 1), y + 1 + uy [] (2 * w + 1)]⟩ := by
        have e0 : next ⟨[(1, .bot)], true, [x + w + 1, y + 3 * w + 1]⟩ = some _ := rfl
        have a1 : (⟨[(1, .bot)], true, [x + 1 + w, y + 1 + 3 * w]⟩ : AState) = ⟨[(1, .bot)], true, [x + w + 1, y + 3 * w + 1]⟩ := by
          (try simp) <;> omega
        rw [a1, e0]; simp [ux, uy]; omega
      have a0 : (⟨odd1 [] (2 * w + 1), true, [x + 1, y + 1]⟩ : AState) = ⟨[(1 + 2 * w, .bot)], true, [x + 1, y + 1]⟩ := by
        simp [odd1]; omega
      rw [a0]
      exact Reach.trans ⟨w, s0⟩ (Reach.one e)
  | cons j r ih =>
    intro w x y
    obtain ⟨n, sp, S, h1, h2⟩ := evs_pop r w
    have s0 := pops0 .seam (evs r w) [] j 1 x y
    have e : next ⟨(1, .seam) :: evs r w, true, [x + 1 + j, y + 1 + 3 * j]⟩ =
        some ⟨odd1 r w, true, [x + j + 2 + 1, y + 3 * j + 3 + 1]⟩ := by
      rw [h1, h2]
      have a1 : (⟨(1, .seam) :: (n + 1, sp) :: S, true, [x + 1 + j, y + 1 + 3 * j]⟩ : AState) =
          ⟨(1, .seam) :: (n + 1, sp) :: S, true, [x + j + 1, y + 3 * j + 1]⟩ := by
        (try simp) <;> omega
      have e0 : next ⟨(1, .seam) :: (n + 1, sp) :: S, true, [x + j + 1, y + 3 * j + 1]⟩ = some _ := rfl
      rw [a1, e0]
    have a0 : (⟨odd1 (j :: r) w, true, [x + 1, y + 1]⟩ : AState) = ⟨(1 + 2 * j, .seam) :: evs r w, true, [x + 1, y + 1]⟩ := by
      simp [odd1]; omega
    have a2 : (⟨[], false, [x + j + 2 + 1 + ux r w, y + 3 * j + 3 + 1 + uy r w]⟩ : AState) =
        ⟨[], false, [x + 1 + ux (j :: r) w, y + 1 + uy (j :: r) w]⟩ := by
      simp [ux, uy]; omega
    rw [a0, ← a2]
    exact Reach.trans ⟨j, s0⟩ (Reach.trans (Reach.one e) (ih w (x + j + 2) (y + 3 * j + 3)))

theorem next_open (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (b : Nat) (B : List Nat) :
    next ⟨(n + 1, sp) :: S, false, (b + 1) :: B⟩ = sweepA 1 .seam ((n, sp) :: S) (b + 1) B := by
  rcases n with _ | _ | n <;> cases sp <;> first | rfl | (rcases S with _ | ⟨⟨_ | _ | m, _ | _ | _⟩, S⟩ <;> first | rfl | (rcases S with _ | ⟨⟨_ | _ | _ | _ | _ | m', _ | _ | _⟩, S⟩ <;> rfl))

/-- One level down: a quarter round on a first block `4k + 5`. -/
theorem descend (L : List Nat) (w k : Nat) :
    Reach ⟨odd3 L w, false, [4 * k + 5, 12 * k + 6]⟩ ⟨odd3 (k :: L) w, false, [3 * k + 5, 9 * k + 6]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := odd3_pop L w
  have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 6]⟩ =
      some ⟨(6 * k + 1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [4, 3]⟩ := by
    have h0 : (4 * k + 4 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 6 := by omega
    have h2 : 2 ≤ 12 * k + 6 := by omega
    have h3 : (12 * k + 6 - 1) % 2 = 1 := by omega
    have h4 : 2 ≤ 1 + (12 * k + 6 - 1) / 2 := by omega
    rw [next_open]
    simp only [sweepA, h0, h2, h3, h4, ↓reduceIte]
    first | done | ((try simp) <;> omega)
  have s1 := pops0 .mark ((2 * k + 3, .seam) :: (n, sp) :: S) [] (3 * k) 1 3 2
  have a1 : (⟨(6 * k + 1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [4, 3]⟩ : AState) =
      ⟨(1 + 2 * (3 * k), .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 + 1, 2 + 1]⟩ := by
    (try simp) <;> omega
  have e2 : next ⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 + 1 + 3 * k, 2 + 1 + 3 * (3 * k)]⟩ =
      some ⟨(2 * k + 3, .seam) :: (n, sp) :: S, false, [3 * k + 5, 9 * k + 6]⟩ := by
    have a : (⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 + 1 + 3 * k, 2 + 1 + 3 * (3 * k)]⟩ : AState) =
        ⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 * k + 3 + 1, 9 * k + 2 + 1]⟩ := by
      (try simp) <;> omega
    have e0 : next ⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 * k + 3 + 1, 9 * k + 2 + 1]⟩ = some _ := rfl
    rw [a, e0]
  rw [a1] at e
  have a3 : odd3 (k :: L) w = (2 * k + 3, .seam) :: (n, sp) :: S := by simp [odd3, h2]
  rw [h1, a3]
  exact Reach.trans (Reach.one e) (Reach.trans ⟨3 * k, s1⟩ (Reach.one e2))

/-- The descent ends on a first block `4k + 7`: the mark run is used up and the stack is ready to unwind. -/
theorem end3 (L : List Nat) (w k : Nat) :
    Reach ⟨odd3 L w, false, [4 * k + 7, 12 * k + 12]⟩ ⟨odd1 ((k + 1) :: L) w, true, [3 * k + 6, 9 * k + 12]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := odd3_pop L w
  have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 6 + 1, 12 * k + 12]⟩ =
      some ⟨(6 * k + 4, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [4, 3]⟩ := by
    have h0 : (4 * k + 6 + 1) % 2 = 1 := by omega
    have h2 : 2 ≤ 12 * k + 12 := by omega
    have h3 : (12 * k + 12 - 1) % 2 = 1 := by omega
    have h4 : 2 ≤ 1 + (12 * k + 12 - 1) / 2 := by omega
    rw [next_open]
    simp only [sweepA, h0, h2, h3, h4, ↓reduceIte]
    first | done | ((try simp) <;> omega)
  have s1 := pops0 .mark ((2 * k + 4, .seam) :: (n, sp) :: S) [] (3 * k + 2) 0 3 2
  have a1 : (⟨(6 * k + 4, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [4, 3]⟩ : AState) =
      ⟨(0 + 2 * (3 * k + 2), .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [3 + 1, 2 + 1]⟩ := by
    (try simp) <;> omega
  have e2 : next ⟨(0, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [3 + 1 + (3 * k + 2), 2 + 1 + 3 * (3 * k + 2)]⟩ =
      some ⟨(2 * k + 3, .seam) :: (n, sp) :: S, true, [3 * k + 6, 9 * k + 12]⟩ := by
    have a : (⟨(0, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [3 + 1 + (3 * k + 2), 2 + 1 + 3 * (3 * k + 2)]⟩ : AState) =
        ⟨(0, .mark) :: (2 * k + 3 + 1, .seam) :: (n, sp) :: S, true, [3 * k + 5 + 1, 9 * k + 8 + 1]⟩ := by
      (try simp) <;> omega
    have e0 : next ⟨(0, .mark) :: (2 * k + 3 + 1, .seam) :: (n, sp) :: S, true, [3 * k + 5 + 1, 9 * k + 8 + 1]⟩ = some _ := rfl
    rw [a, e0]
  rw [a1] at e
  have a3 : odd1 ((k + 1) :: L) w = (2 * k + 3, .seam) :: (n, sp) :: S := by simp [odd1, h2]; omega
  rw [h1, a3]
  exact Reach.trans (Reach.one e) (Reach.trans ⟨3 * k + 2, s1⟩ (Reach.one e2))

/-- The descent ends on a first block `4k + 8`: the opening lands on the second block at once. -/
theorem end0 (L : List Nat) (w k : Nat) :
    Reach ⟨odd3 L w, false, [4 * k + 8, 12 * k + 15]⟩ ⟨odd1 ((k + 1) :: L) w, true, [12 * k + 15, 3]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := odd3_pop L w
  have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 7 + 1, 12 * k + 15]⟩ =
      some ⟨(2 * k + 3, .seam) :: (n, sp) :: S, true, [12 * k + 15, 3]⟩ := by
    have h0 : ¬ (4 * k + 7 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 15 := by omega
    have h2 : 2 ≤ 1 + (4 * k + 7 + 1) / 2 := by omega
    rw [next_open]
    simp only [sweepA, bump3, h0, h1, h2, ↓reduceIte]
    first | done | ((try simp) <;> omega)
  have a3 : odd1 ((k + 1) :: L) w = (2 * k + 3, .seam) :: (n, sp) :: S := by simp [odd1, h2]; omega
  rw [h1, a3]
  exact Reach.one e

/-- The end of a round that has reached the quarter-round shape with first block `a`: `fuel` levels at most.
`none` when the descent meets a first block that is 2 mod 4 (there the round ends with more than two blocks). -/
def deepEnd : Nat → Nat → List Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, a, L, v =>
    if a % 4 = 1 then (if 5 ≤ a then deepEnd f ((3 * a + 5) / 4) ((a - 5) / 4 :: L) v else none)
    else if a % 4 = 3 then
      (if 7 ≤ a then some ((3 * a + 3) / 4 + ux ((a - 3) / 4 :: L) v, (9 * a - 15) / 4 + uy ((a - 3) / 4 :: L) v) else none)
    else if a % 4 = 0 then
      (if 8 ≤ a then some (3 * a - 9 + ux ((a - 4) / 4 :: L) v, 3 + uy ((a - 4) / 4 :: L) v) else none)
    else none

/-- Any number of levels down and back: the round ends with the two blocks `deepEnd` computes. -/
theorem deep_round : ∀ (f a : Nat) (L : List Nat) (v x y : Nat), deepEnd f a L v = some (x, y) →
    Reach ⟨odd3 L v, false, [a, 3 * a - 9]⟩ ⟨[], false, [x, y]⟩ := by
  intro f
  induction f with
  | zero => intro a L v x y h; simp [deepEnd] at h
  | succ f ih =>
    intro a L v x y h
    unfold deepEnd at h
    by_cases c1 : a % 4 = 1
    · simp only [c1, ↓reduceIte] at h
      by_cases c5 : 5 ≤ a
      · simp only [c5, ↓reduceIte] at h
        obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 5 := ⟨(a - 5) / 4, by omega⟩
        have a1 : (3 * (4 * k + 5) + 5) / 4 = 3 * k + 5 := by omega
        have a2 : (4 * k + 5 - 5) / 4 = k := by omega
        rw [a1, a2] at h
        have r := ih _ _ _ _ _ h
        have a3 : 3 * (3 * k + 5) - 9 = 9 * k + 6 := by omega
        have a4 : 3 * (4 * k + 5) - 9 = 12 * k + 6 := by omega
        rw [a3] at r; rw [a4]
        exact Reach.trans (descend L v k) r
      · simp only [c5, ↓reduceIte] at h; cases h
    · simp only [c1, ↓reduceIte] at h
      by_cases c3 : a % 4 = 3
      · simp only [c3, ↓reduceIte] at h
        by_cases c7 : 7 ≤ a
        · simp only [c7, ↓reduceIte] at h
          obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 7 := ⟨(a - 7) / 4, by omega⟩
          have a2 : (4 * k + 7 - 3) / 4 = k + 1 := by omega
          rw [a2] at h
          have hx : x = 3 * k + 5 + 1 + ux ((k + 1) :: L) v := by
            have := congrArg Prod.fst (Option.some.inj h); simp at this; omega
          have hy : y = 9 * k + 11 + 1 + uy ((k + 1) :: L) v := by
            have := congrArg Prod.snd (Option.some.inj h); simp at this; omega
          have a4 : 3 * (4 * k + 7) - 9 = 12 * k + 12 := by omega
          rw [a4, hx, hy]
          exact Reach.trans (end3 L v k) (unwind ((k + 1) :: L) v (3 * k + 5) (9 * k + 11))
        · simp only [c7, ↓reduceIte] at h; cases h
      · simp only [c3, ↓reduceIte] at h
        by_cases c0 : a % 4 = 0
        · simp only [c0, ↓reduceIte] at h
          by_cases c8 : 8 ≤ a
          · simp only [c8, ↓reduceIte] at h
            obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 8 := ⟨(a - 8) / 4, by omega⟩
            have a2 : (4 * k + 8 - 4) / 4 = k + 1 := by omega
            rw [a2] at h
            have hx : x = 12 * k + 14 + 1 + ux ((k + 1) :: L) v := by
              have := congrArg Prod.fst (Option.some.inj h); simp at this; omega
            have hy : y = 2 + 1 + uy ((k + 1) :: L) v := by
              have := congrArg Prod.snd (Option.some.inj h); simp at this; omega
            have a4 : 3 * (4 * k + 8) - 9 = 12 * k + 15 := by omega
            rw [a4, hx, hy]
            exact Reach.trans (end0 L v k) (unwind ((k + 1) :: L) v (12 * k + 14) 2)
          · simp only [c8, ↓reduceIte] at h; cases h
        · simp only [c0, ↓reduceIte] at h; cases h

/-! The third ending: a first block `4k + 6`.  The opening lands at once and leaves an even run on top; every run
of the stack then ends in a split, which puts a new first block in front, so the round ends with one block more
per level. -/

/-- The left end with general blocks behind: the last run gives its pairs and the round is over. -/
theorem bottom (v x y : Nat) (B : List Nat) :
    Reach ⟨[(v, .bot)], true, (x + 1) :: (y + 1) :: B⟩ ⟨[], false, (x + 1 + (v + 1) / 2) :: (y + 1 + (3 * (v / 2) + 3)) :: B⟩ := by
  obtain ⟨w, hv | hv⟩ : ∃ w, v = 2 * w ∨ v = 2 * w + 1 := ⟨v / 2, by omega⟩
  · subst hv
    have s0 := pops0 .bot [] B w 0 x y
    have e : next ⟨[(0, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ =
        some ⟨[], false, (x + 1 + (2 * w + 1) / 2) :: (y + 1 + (3 * (2 * w / 2) + 3)) :: B⟩ := by
      have e0 : next ⟨[(0, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ = some _ := rfl
      have a1 : (⟨[(0, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ : AState) = ⟨[(0, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ := by
        (try simp) <;> omega
      rw [a1, e0]; simp; omega
    have a0 : (⟨[(2 * w, .bot)], true, (x + 1) :: (y + 1) :: B⟩ : AState) = ⟨[(0 + 2 * w, .bot)], true, (x + 1) :: (y + 1) :: B⟩ := by
      simp
    rw [a0]
    exact Reach.trans ⟨w, s0⟩ (Reach.one e)
  · subst hv
    have s0 := pops0 .bot [] B w 1 x y
    have e : next ⟨[(1, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ =
        some ⟨[], false, (x + 1 + (2 * w + 1 + 1) / 2) :: (y + 1 + (3 * ((2 * w + 1) / 2) + 3)) :: B⟩ := by
      have e0 : next ⟨[(1, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ = some _ := rfl
      have a1 : (⟨[(1, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ : AState) = ⟨[(1, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ := by
        (try simp) <;> omega
      rw [a1, e0]; simp; omega
    have a0 : (⟨[(2 * w + 1, .bot)], true, (x + 1) :: (y + 1) :: B⟩ : AState) = ⟨[(1 + 2 * w, .bot)], true, (x + 1) :: (y + 1) :: B⟩ := by
      simp; omega
    rw [a0]
    exact Reach.trans ⟨w, s0⟩ (Reach.one e)

/-- The blocks at the end of the round when the stack is unwound by splits: top run `2j`, then `evs L (u + 1)`. -/
def w2 : Nat → List Nat → Nat → Nat → Nat → List Nat → List Nat
  | j, [], u, x, y, B => (1 + (u + 1) / 2) :: (x + j + 3 + 1 + (3 * (u / 2) + 3)) :: (y + 3 * j + 1) :: B
  | j, j' :: r, u, x, y, B => w2 j' r u 0 (x + j + 3) ((y + 3 * j + 1) :: B)

/-- Unwinding by splits. -/
theorem unwind2 : ∀ (L : List Nat) (j u x y : Nat) (B : List Nat),
    Reach ⟨(2 * j, .seam) :: evs L (u + 1), true, (x + 1) :: (y + 1) :: B⟩ ⟨[], false, w2 j L u x y B⟩ := by
  intro L
  induction L with
  | nil =>
    intro j u x y B
    have s0 := pops0 .seam (evs [] (u + 1)) B j 0 x y
    have e : next ⟨(0, .seam) :: evs [] (u + 1), true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ =
        some ⟨[(u, .bot)], true, (0 + 1) :: (x + j + 3 + 1) :: (y + 3 * j + 1) :: B⟩ := by
      have a1 : (⟨(0, .seam) :: evs [] (u + 1), true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ : AState) =
          ⟨(0, .seam) :: (u + 2, .bot) :: [], true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ := by
        simp [evs]; omega
      have e0 : next ⟨(0, .seam) :: (u + 2, .bot) :: [], true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ = some _ := rfl
      rw [a1, e0]
    have a0 : (⟨(2 * j, .seam) :: evs [] (u + 1), true, (x + 1) :: (y + 1) :: B⟩ : AState) =
        ⟨(0 + 2 * j, .seam) :: evs [] (u + 1), true, (x + 1) :: (y + 1) :: B⟩ := by simp
    have r := bottom u 0 (x + j + 3) ((y + 3 * j + 1) :: B)
    have a2 : (⟨[], false, (0 + 1 + (u + 1) / 2) :: (x + j + 3 + 1 + (3 * (u / 2) + 3)) :: (y + 3 * j + 1) :: B⟩ : AState) =
        ⟨[], false, w2 j [] u x y B⟩ := by simp [w2]
    rw [a0, ← a2]
    exact Reach.trans ⟨j, s0⟩ (Reach.trans (Reach.one e) r)
  | cons j' r ih =>
    intro j u x y B
    have s0 := pops0 .seam (evs (j' :: r) (u + 1)) B j 0 x y
    have e : next ⟨(0, .seam) :: evs (j' :: r) (u + 1), true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ =
        some ⟨(2 * j', .seam) :: evs r (u + 1), true, (0 + 1) :: (x + j + 3 + 1) :: (y + 3 * j + 1) :: B⟩ := by
      have a1 : (⟨(0, .seam) :: evs (j' :: r) (u + 1), true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ : AState) =
          ⟨(0, .seam) :: (2 * j' + 2, .seam) :: evs r (u + 1), true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ := by
        simp [evs]; omega
      have e0 : next ⟨(0, .seam) :: (2 * j' + 2, .seam) :: evs r (u + 1), true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ = some _ := rfl
      rw [a1, e0]
    have a0 : (⟨(2 * j, .seam) :: evs (j' :: r) (u + 1), true, (x + 1) :: (y + 1) :: B⟩ : AState) =
        ⟨(0 + 2 * j, .seam) :: evs (j' :: r) (u + 1), true, (x + 1) :: (y + 1) :: B⟩ := by simp
    rw [a0]
    exact Reach.trans ⟨j, s0⟩ (Reach.trans (Reach.one e) (ih j' u 0 (x + j + 3) ((y + 3 * j + 1) :: B)))

/-- The descent ends on a first block `4k + 6`. -/
theorem end2 (L : List Nat) (w k : Nat) :
    Reach ⟨odd3 L w, false, [4 * k + 6, 12 * k + 9]⟩ ⟨(2 * (k + 1), .seam) :: evs L w, true, [12 * k + 8 + 1, 2 + 1]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := odd3_pop L w
  have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 5 + 1, 12 * k + 9]⟩ =
      some ⟨(2 * (k + 1), .seam) :: (n, sp) :: S, true, [12 * k + 8 + 1, 2 + 1]⟩ := by
    have h0 : ¬ (4 * k + 5 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 9 := by omega
    have h2 : 2 ≤ 1 + (4 * k + 5 + 1) / 2 := by omega
    rw [next_open]
    simp only [sweepA, bump3, h0, h1, h2, ↓reduceIte]
    first | done | ((try simp) <;> omega)
  rw [h1, h2]
  exact Reach.one e

/-- The end of a round whose descent ends on a first block 2 mod 4: all its blocks. -/
def deepEnd2 : Nat → Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _, _ => none
  | f + 1, a, L, u =>
    if a % 4 = 1 then (if 5 ≤ a then deepEnd2 f ((3 * a + 5) / 4) ((a - 5) / 4 :: L) u else none)
    else if a % 4 = 2 then (if 6 ≤ a then some (w2 ((a - 2) / 4) L u (3 * a - 10) 2 []) else none)
    else none

theorem deep_round2 : ∀ (f a : Nat) (L : List Nat) (u : Nat) (R : List Nat), deepEnd2 f a L u = some R →
    Reach ⟨odd3 L (u + 1), false, [a, 3 * a - 9]⟩ ⟨[], false, R⟩ := by
  intro f
  induction f with
  | zero => intro a L u R h; simp [deepEnd2] at h
  | succ f ih =>
    intro a L u R h
    unfold deepEnd2 at h
    by_cases c1 : a % 4 = 1
    · simp only [c1, ↓reduceIte] at h
      by_cases c5 : 5 ≤ a
      · simp only [c5, ↓reduceIte] at h
        obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 5 := ⟨(a - 5) / 4, by omega⟩
        have a1 : (3 * (4 * k + 5) + 5) / 4 = 3 * k + 5 := by omega
        have a2 : (4 * k + 5 - 5) / 4 = k := by omega
        rw [a1, a2] at h
        have r := ih _ _ _ _ h
        have a3 : 3 * (3 * k + 5) - 9 = 9 * k + 6 := by omega
        have a4 : 3 * (4 * k + 5) - 9 = 12 * k + 6 := by omega
        rw [a3] at r; rw [a4]
        exact Reach.trans (descend L (u + 1) k) r
      · simp only [c5, ↓reduceIte] at h; cases h
    · simp only [c1, ↓reduceIte] at h
      by_cases c2 : a % 4 = 2
      · simp only [c2, ↓reduceIte] at h
        by_cases c6 : 6 ≤ a
        · simp only [c6, ↓reduceIte] at h
          obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 6 := ⟨(a - 6) / 4, by omega⟩
          have a2 : (4 * k + 6 - 2) / 4 = k + 1 := by omega
          have a5 : 3 * (4 * k + 6) - 10 = 12 * k + 8 := by omega
          rw [a2, a5] at h
          have a4 : 3 * (4 * k + 6) - 9 = 12 * k + 9 := by omega
          rw [a4, ← Option.some.inj h]
          exact Reach.trans (end2 L (u + 1) k) (unwind2 L (k + 1) u (12 * k + 8) 2 [])
        · simp only [c6, ↓reduceIte] at h; cases h
      · simp only [c2, ↓reduceIte] at h; cases h

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! The first quarter of a round from the two classes (generated by `tools/py/g13/atm/deepstart.py 1`). -/

/-- The first quarter of a round from `[b, c]` with b = 1 mod 4 (from 5) and c = 5 mod 16 (from 21). -/
theorem deep_start1_c5 (q m : Nat) :
    iterA ((1) + ((4 * m + 3) + ((1) + ((1) + ((3 * m + 3) + ((1))))))) ⟨[], false, [4 * q + 5, 16 * m + 21]⟩ = some ⟨[(2 * m + 3, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 5, 16 * m + 21]⟩ = some ⟨[(8 * m + 7, .mark), (2 * q + 3, .bot)], true, [1, 6]⟩ := by
    have a1 : (⟨[], false, [4 * q + 5, 16 * m + 21]⟩ : AState) = ⟨[], false, [4 * q + 4 + 1, 16 * m + 21]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 4 + 1, 16 * m + 21]⟩ = some ⟨[(8 * m + 7, .mark), (2 * q + 3, .bot)], true, [1, 6]⟩ := by
      have h0 : (4 * q + 4 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 16 * m + 21 := by omega
      have h2 : 2 ≤ 16 * m + 21 := by omega
      have h3 : ¬ (16 * m + 21 - 1) % 2 = 1 := by omega
      have h4 : 4 ≤ 1 + (16 * m + 21 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (4 * m + 3) ⟨[(8 * m + 7, .mark), (2 * q + 3, .bot)], true, [1, 6]⟩ = some ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ := by
    have a1 : (⟨[(8 * m + 7, .mark), (2 * q + 3, .bot)], true, [1, 6]⟩ : AState) = ⟨[(1 + 2 * (4 * m + 3), .mark), (2 * q + 3, .bot)], true, [0 + 1, 5 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 3, .bot)], true, [0 + 1 + (4 * m + 3), 5 + 1 + 3 * (4 * m + 3)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ = some ⟨[(2 * q + 3, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ : AState) = ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 3 + 1, 12 * m + 14 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 3 + 1, 12 * m + 14 + 1]⟩ = some ⟨[(2 * q + 3, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 3 + 1, 12 * m + 14 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s3 : iterA (1) ⟨[(2 * q + 3, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ := by
    have a1 : (⟨[(2 * q + 3, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ : AState) = ⟨[(2 * q + 2 + 1, .bot)], false, [4 * m + 4 + 1, 12 * m + 18]⟩ := by (try simp) <;> omega
    have e : next ⟨[(2 * q + 2 + 1, .bot)], false, [4 * m + 4 + 1, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ := by
      have h0 : (4 * m + 4 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 12 * m + 18 := by omega
      have h2 : 2 ≤ 12 * m + 18 := by omega
      have h3 : (12 * m + 18 - 1) % 2 = 1 := by omega
      have h4 : 2 ≤ 1 + (12 * m + 18 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s4 : iterA (3 * m + 3) ⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ = some ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by
    have a1 : (⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ : AState) = ⟨[(1 + 2 * (3 * m + 3), .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 + 1 + (3 * m + 3), 2 + 1 + 3 * (3 * m + 3)]⟩ : AState) = ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s5 : iterA (1) ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ = some ⟨[(2 * m + 3, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ : AState) = ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some ⟨[(2 * m + 3, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 2, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (iterA_chain _ _ _ _ _ s2 (iterA_chain _ _ _ _ _ s3 (iterA_chain _ _ _ _ _ s4 (s5)))))

/-- The first quarter of a round from `[b, c]` with b = 1 mod 4 (from 5) and c = 6 mod 16 (from 22). -/
theorem deep_start1_c6 (q m : Nat) :
    iterA ((1) + ((4 * m + 4) + ((1) + ((1) + ((3 * m + 3) + ((1))))))) ⟨[], false, [4 * q + 5, 16 * m + 22]⟩ = some ⟨[(2 * m + 5, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 5, 16 * m + 22]⟩ = some ⟨[(8 * m + 9, .mark), (2 * q + 3, .bot)], true, [4, 3]⟩ := by
    have a1 : (⟨[], false, [4 * q + 5, 16 * m + 22]⟩ : AState) = ⟨[], false, [4 * q + 4 + 1, 16 * m + 22]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 4 + 1, 16 * m + 22]⟩ = some ⟨[(8 * m + 9, .mark), (2 * q + 3, .bot)], true, [4, 3]⟩ := by
      have h0 : (4 * q + 4 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 16 * m + 22 := by omega
      have h2 : 2 ≤ 16 * m + 22 := by omega
      have h3 : (16 * m + 22 - 1) % 2 = 1 := by omega
      have h4 : 2 ≤ 1 + (16 * m + 22 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (4 * m + 4) ⟨[(8 * m + 9, .mark), (2 * q + 3, .bot)], true, [4, 3]⟩ = some ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ := by
    have a1 : (⟨[(8 * m + 9, .mark), (2 * q + 3, .bot)], true, [4, 3]⟩ : AState) = ⟨[(1 + 2 * (4 * m + 4), .mark), (2 * q + 3, .bot)], true, [3 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 3, .bot)], true, [3 + 1 + (4 * m + 4), 2 + 1 + 3 * (4 * m + 4)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ = some ⟨[(2 * q + 3, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ : AState) = ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 7 + 1, 12 * m + 14 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 7 + 1, 12 * m + 14 + 1]⟩ = some ⟨[(2 * q + 3, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 3, .bot)], true, [4 * m + 7 + 1, 12 * m + 14 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s3 : iterA (1) ⟨[(2 * q + 3, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ := by
    have a1 : (⟨[(2 * q + 3, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ : AState) = ⟨[(2 * q + 2 + 1, .bot)], false, [4 * m + 8 + 1, 12 * m + 18]⟩ := by (try simp) <;> omega
    have e : next ⟨[(2 * q + 2 + 1, .bot)], false, [4 * m + 8 + 1, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ := by
      have h0 : (4 * m + 8 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 12 * m + 18 := by omega
      have h2 : 2 ≤ 12 * m + 18 := by omega
      have h3 : (12 * m + 18 - 1) % 2 = 1 := by omega
      have h4 : 2 ≤ 1 + (12 * m + 18 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s4 : iterA (3 * m + 3) ⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ = some ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by
    have a1 : (⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [4, 3]⟩ : AState) = ⟨[(1 + 2 * (3 * m + 3), .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 + 1 + (3 * m + 3), 2 + 1 + 3 * (3 * m + 3)]⟩ : AState) = ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s5 : iterA (1) ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ = some ⟨[(2 * m + 5, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ : AState) = ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some ⟨[(2 * m + 5, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 2, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (iterA_chain _ _ _ _ _ s2 (iterA_chain _ _ _ _ _ s3 (iterA_chain _ _ _ _ _ s4 (s5)))))

/-- The first quarter of a round from `[b, c]` with b = 3 mod 4 (from 3) and c = 5 mod 16 (from 21). -/
theorem deep_start3_c5 (q m : Nat) :
    iterA ((1) + ((4 * m + 3) + ((1) + ((1) + ((3 * m + 3) + ((1))))))) ⟨[], false, [4 * q + 3, 16 * m + 21]⟩ = some ⟨[(2 * m + 3, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 3, 16 * m + 21]⟩ = some ⟨[(8 * m + 7, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ := by
    have a1 : (⟨[], false, [4 * q + 3, 16 * m + 21]⟩ : AState) = ⟨[], false, [4 * q + 2 + 1, 16 * m + 21]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 2 + 1, 16 * m + 21]⟩ = some ⟨[(8 * m + 7, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ := by
      have h0 : (4 * q + 2 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 16 * m + 21 := by omega
      have h2 : 2 ≤ 16 * m + 21 := by omega
      have h3 : ¬ (16 * m + 21 - 1) % 2 = 1 := by omega
      have h4 : 4 ≤ 1 + (16 * m + 21 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (4 * m + 3) ⟨[(8 * m + 7, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ = some ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ := by
    have a1 : (⟨[(8 * m + 7, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ : AState) = ⟨[(1 + 2 * (4 * m + 3), .mark), (2 * q + 2, .bot)], true, [0 + 1, 5 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [0 + 1 + (4 * m + 3), 5 + 1 + 3 * (4 * m + 3)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 4, 12 * m + 15]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 3 + 1, 12 * m + 14 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 3 + 1, 12 * m + 14 + 1]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 3 + 1, 12 * m + 14 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s3 : iterA (1) ⟨[(2 * q + 2, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ := by
    have a1 : (⟨[(2 * q + 2, .bot)], false, [4 * m + 5, 12 * m + 18]⟩ : AState) = ⟨[(2 * q + 1 + 1, .bot)], false, [4 * m + 4 + 1, 12 * m + 18]⟩ := by (try simp) <;> omega
    have e : next ⟨[(2 * q + 1 + 1, .bot)], false, [4 * m + 4 + 1, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ := by
      have h0 : (4 * m + 4 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 12 * m + 18 := by omega
      have h2 : 2 ≤ 12 * m + 18 := by omega
      have h3 : (12 * m + 18 - 1) % 2 = 1 := by omega
      have h4 : 2 ≤ 1 + (12 * m + 18 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s4 : iterA (3 * m + 3) ⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ = some ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by
    have a1 : (⟨[(6 * m + 7, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ : AState) = ⟨[(1 + 2 * (3 * m + 3), .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 + 1 + (3 * m + 3), 2 + 1 + 3 * (3 * m + 3)]⟩ : AState) = ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s5 : iterA (1) ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ = some ⟨[(2 * m + 3, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ : AState) = ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some ⟨[(2 * m + 3, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * m + 3, .seam), (2 * q + 1, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (iterA_chain _ _ _ _ _ s2 (iterA_chain _ _ _ _ _ s3 (iterA_chain _ _ _ _ _ s4 (s5)))))

/-- The first quarter of a round from `[b, c]` with b = 3 mod 4 (from 3) and c = 6 mod 16 (from 22). -/
theorem deep_start3_c6 (q m : Nat) :
    iterA ((1) + ((4 * m + 4) + ((1) + ((1) + ((3 * m + 3) + ((1))))))) ⟨[], false, [4 * q + 3, 16 * m + 22]⟩ = some ⟨[(2 * m + 5, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 3, 16 * m + 22]⟩ = some ⟨[(8 * m + 9, .mark), (2 * q + 2, .bot)], true, [4, 3]⟩ := by
    have a1 : (⟨[], false, [4 * q + 3, 16 * m + 22]⟩ : AState) = ⟨[], false, [4 * q + 2 + 1, 16 * m + 22]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 2 + 1, 16 * m + 22]⟩ = some ⟨[(8 * m + 9, .mark), (2 * q + 2, .bot)], true, [4, 3]⟩ := by
      have h0 : (4 * q + 2 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 16 * m + 22 := by omega
      have h2 : 2 ≤ 16 * m + 22 := by omega
      have h3 : (16 * m + 22 - 1) % 2 = 1 := by omega
      have h4 : 2 ≤ 1 + (16 * m + 22 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (4 * m + 4) ⟨[(8 * m + 9, .mark), (2 * q + 2, .bot)], true, [4, 3]⟩ = some ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ := by
    have a1 : (⟨[(8 * m + 9, .mark), (2 * q + 2, .bot)], true, [4, 3]⟩ : AState) = ⟨[(1 + 2 * (4 * m + 4), .mark), (2 * q + 2, .bot)], true, [3 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [3 + 1 + (4 * m + 4), 2 + 1 + 3 * (4 * m + 4)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 8, 12 * m + 15]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 7 + 1, 12 * m + 14 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 7 + 1, 12 * m + 14 + 1]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 7 + 1, 12 * m + 14 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s3 : iterA (1) ⟨[(2 * q + 2, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ := by
    have a1 : (⟨[(2 * q + 2, .bot)], false, [4 * m + 9, 12 * m + 18]⟩ : AState) = ⟨[(2 * q + 1 + 1, .bot)], false, [4 * m + 8 + 1, 12 * m + 18]⟩ := by (try simp) <;> omega
    have e : next ⟨[(2 * q + 1 + 1, .bot)], false, [4 * m + 8 + 1, 12 * m + 18]⟩ = some ⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ := by
      have h0 : (4 * m + 8 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 12 * m + 18 := by omega
      have h2 : 2 ≤ 12 * m + 18 := by omega
      have h3 : (12 * m + 18 - 1) % 2 = 1 := by omega
      have h4 : 2 ≤ 1 + (12 * m + 18 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s4 : iterA (3 * m + 3) ⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ = some ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by
    have a1 : (⟨[(6 * m + 7, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [4, 3]⟩ : AState) = ⟨[(1 + 2 * (3 * m + 3), .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 + 1 + (3 * m + 3), 2 + 1 + 3 * (3 * m + 3)]⟩ : AState) = ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s5 : iterA (1) ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ = some ⟨[(2 * m + 5, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 7, 9 * m + 12]⟩ : AState) = ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some ⟨[(2 * m + 5, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * m + 5, .seam), (2 * q + 1, .bot)], true, [3 * m + 6 + 1, 9 * m + 11 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (iterA_chain _ _ _ _ _ s2 (iterA_chain _ _ _ _ _ s3 (iterA_chain _ _ _ _ _ s4 (s5)))))

/-- Round starts `[4q + 5, 16m + 21]`: the round ends with the two blocks `deepEnd` computes, at any depth. -/
theorem deep1_c5 (q m f x y : Nat) (h : deepEnd f (3 * m + 8) [m] (2 * q + 1) = some (x, y)) :
    Reach ⟨[], false, [4 * q + 5, 16 * m + 21]⟩ ⟨[], false, [x, y]⟩ := by
  have s := deep_start1_c5 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * m + 3, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m] (2 * q + 1), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

/-- Round starts `[4q + 5, 16m + 22]`. -/
theorem deep1_c6 (q m f x y : Nat) (h : deepEnd f (3 * m + 8) [m + 1] (2 * q + 1) = some (x, y)) :
    Reach ⟨[], false, [4 * q + 5, 16 * m + 22]⟩ ⟨[], false, [x, y]⟩ := by
  have s := deep_start1_c6 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * m + 5, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m + 1] (2 * q + 1), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

/-- Round starts `[4q + 3, 16m + 21]`. -/
theorem deep3_c5 (q m f x y : Nat) (h : deepEnd f (3 * m + 8) [m] (2 * q) = some (x, y)) :
    Reach ⟨[], false, [4 * q + 3, 16 * m + 21]⟩ ⟨[], false, [x, y]⟩ := by
  have s := deep_start3_c5 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * m + 3, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m] (2 * q), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

/-- Round starts `[4q + 3, 16m + 22]`. -/
theorem deep3_c6 (q m f x y : Nat) (h : deepEnd f (3 * m + 8) [m + 1] (2 * q) = some (x, y)) :
    Reach ⟨[], false, [4 * q + 3, 16 * m + 22]⟩ ⟨[], false, [x, y]⟩ := by
  have s := deep_start3_c6 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * m + 5, .seam), (2 * q + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m + 1] (2 * q), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

/-- Two examples: `[9, 293]` (two levels, the next round start is `[82, 234]`) and `[9, 1157]` (three levels). -/
example : Reach ⟨[], false, [9, 293]⟩ ⟨[], false, [82, 234]⟩ := deep1_c5 1 17 5 82 234 (by decide)
example : Reach ⟨[], false, [9, 1157]⟩ ⟨[], false, [300, 885]⟩ := deep1_c5 1 71 5 300 885 (by decide)

/-- Every descent ends: from a first block of at least 6 one of the two functions gives the end of the round. -/
theorem deep_total : ∀ (a : Nat), 6 ≤ a → ∀ (L : List Nat) (v u : Nat),
    ∃ f, (∃ p, deepEnd f a L v = some p) ∨ (∃ R, deepEnd2 f a L u = some R) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro h6 L v u
    by_cases c1 : a % 4 = 1
    · have c5 : 5 ≤ a := by omega
      have hlt : (3 * a + 5) / 4 < a := by omega
      have hge : 6 ≤ (3 * a + 5) / 4 := by omega
      obtain ⟨f, hf⟩ := ih _ hlt hge ((a - 5) / 4 :: L) v u
      refine ⟨f + 1, ?_⟩
      simp only [deepEnd, deepEnd2, c1, c5, ↓reduceIte]
      exact hf
    · by_cases c3 : a % 4 = 3
      · refine ⟨1, Or.inl ?_⟩
        have c7 : 7 ≤ a := by omega
        simp [deepEnd, c3, c7]
      · by_cases c0 : a % 4 = 0
        · refine ⟨1, Or.inl ?_⟩
          have c8 : 8 ≤ a := by omega
          simp [deepEnd, c0, c8]
        · refine ⟨1, Or.inr ?_⟩
          have c2 : a % 4 = 2 := by omega
          simp [deepEnd2, c2, h6]

/-- The third ending for the four classes of round starts: all blocks of the next round start. -/
theorem deep1_c5' (q m f : Nat) (R : List Nat) (h : deepEnd2 f (3 * m + 8) [m] (2 * q) = some R) :
    Reach ⟨[], false, [4 * q + 5, 16 * m + 21]⟩ ⟨[], false, R⟩ := by
  have s := deep_start1_c5 q m
  have r := deep_round2 _ _ _ _ _ h
  have a : (⟨[(2 * m + 3, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m] (2 * q + 1), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

theorem deep1_c6' (q m f : Nat) (R : List Nat) (h : deepEnd2 f (3 * m + 8) [m + 1] (2 * q) = some R) :
    Reach ⟨[], false, [4 * q + 5, 16 * m + 22]⟩ ⟨[], false, R⟩ := by
  have s := deep_start1_c6 q m
  have r := deep_round2 _ _ _ _ _ h
  have a : (⟨[(2 * m + 5, .seam), (2 * q + 2, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m + 1] (2 * q + 1), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

theorem deep3_c5' (q m f : Nat) (R : List Nat) (h : deepEnd2 f (3 * m + 8) [m] (2 * q + 1) = some R) :
    Reach ⟨[], false, [4 * q + 7, 16 * m + 21]⟩ ⟨[], false, R⟩ := by
  have s := deep_start3_c5 (q + 1) m
  have r := deep_round2 _ _ _ _ _ h
  have a : (⟨[(2 * m + 3, .seam), (2 * (q + 1) + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m] (2 * q + 1 + 1), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  have b : (⟨[], false, [4 * (q + 1) + 3, 16 * m + 21]⟩ : AState) = ⟨[], false, [4 * q + 7, 16 * m + 21]⟩ := by simp; omega
  rw [b] at s
  exact Reach.trans ⟨_, s⟩ r

theorem deep3_c6' (q m f : Nat) (R : List Nat) (h : deepEnd2 f (3 * m + 8) [m + 1] (2 * q + 1) = some R) :
    Reach ⟨[], false, [4 * q + 7, 16 * m + 22]⟩ ⟨[], false, R⟩ := by
  have s := deep_start3_c6 (q + 1) m
  have r := deep_round2 _ _ _ _ _ h
  have a : (⟨[(2 * m + 5, .seam), (2 * (q + 1) + 1, .bot)], false, [3 * m + 8, 9 * m + 15]⟩ : AState) =
      ⟨odd3 [m + 1] (2 * q + 1 + 1), false, [3 * m + 8, 3 * (3 * m + 8) - 9]⟩ := by simp [odd3, evs]; omega
  rw [a] at s
  have b : (⟨[], false, [4 * (q + 1) + 3, 16 * m + 22]⟩ : AState) = ⟨[], false, [4 * q + 7, 16 * m + 22]⟩ := by simp; omega
  rw [b] at s
  exact Reach.trans ⟨_, s⟩ r

/-- An example three levels deep: `[9, 773]` gives six blocks. -/
example : Reach ⟨[], false, [9, 773]⟩ ⟨[], false, [2, 57, 181, 139, 354, 66]⟩ := deep1_c5' 1 47 5 _ (by decide)

/-- The two classes are closed: for odd `b` and `c = 5` or `6 mod 16` (from the offsets shown) the round ends, at
whatever depth, and its end is what `deepEnd` or `deepEnd2` computes. -/
theorem round_ends1_c5 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * q + 5, 16 * m + 21]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, ⟨⟨x, y⟩, h⟩ | ⟨R, h⟩⟩ := deep_total (3 * m + 8) (by omega) [m] (2 * q + 1) (2 * q)
  · exact ⟨_, deep1_c5 q m f x y h⟩
  · exact ⟨_, deep1_c5' q m f R h⟩

theorem round_ends1_c6 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * q + 5, 16 * m + 22]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, ⟨⟨x, y⟩, h⟩ | ⟨R, h⟩⟩ := deep_total (3 * m + 8) (by omega) [m + 1] (2 * q + 1) (2 * q)
  · exact ⟨_, deep1_c6 q m f x y h⟩
  · exact ⟨_, deep1_c6' q m f R h⟩

theorem round_ends3_c5 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * q + 7, 16 * m + 21]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, ⟨⟨x, y⟩, h⟩ | ⟨R, h⟩⟩ := deep_total (3 * m + 8) (by omega) [m] (2 * (q + 1)) (2 * q + 1)
  · have := deep3_c5 (q + 1) m f x y h
    have b : (⟨[], false, [4 * (q + 1) + 3, 16 * m + 21]⟩ : AState) = ⟨[], false, [4 * q + 7, 16 * m + 21]⟩ := by simp; omega
    rw [b] at this; exact ⟨_, this⟩
  · exact ⟨_, deep3_c5' q m f R h⟩

theorem round_ends3_c6 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * q + 7, 16 * m + 22]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, ⟨⟨x, y⟩, h⟩ | ⟨R, h⟩⟩ := deep_total (3 * m + 8) (by omega) [m + 1] (2 * (q + 1)) (2 * q + 1)
  · have := deep3_c6 (q + 1) m f x y h
    have b : (⟨[], false, [4 * (q + 1) + 3, 16 * m + 22]⟩ : AState) = ⟨[], false, [4 * q + 7, 16 * m + 22]⟩ := by simp; omega
    rw [b] at this; exact ⟨_, this⟩
  · exact ⟨_, deep3_c6' q m f R h⟩

end H77933
