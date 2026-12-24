import Atm
import AtmFast
import RoundMap
/-! Rounds of 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA that descend through any number of quarter rounds.

Two kinds of quarter round alternate.  Kind P opens on a first block `a` with second block `3a - 6`, kind Q on
`a` with second block `3a + 3`.  P with `a = 1 mod 4` leads to Q with `(3a - 7) / 4`, Q with `a = 3 mod 4` leads to P
with `(3a + 15) / 4`, each leaving one more run on the stack (`descendP`, `descendQ`).  In every other case the
frame comes on and the whole stack is unwound (`gun_sound`): a run with an odd number of pairs is used up and the
run below loses a pair; a run with an even number ends in a split, which puts a new first block in front, and the
run below loses two.  `deep_round` joins these by induction over the depth. -/
namespace H97059
open TM

/-- `a` reaches `a'` by moves of the arithmetic machine. -/
def Reach (a a' : AState) : Prop := ∃ n, iterA n a = some a'

theorem Reach.trans {a b c : AState} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨j, hj⟩ := h1; obtain ⟨k, hk⟩ := h2
  exact ⟨j + k, iterA_chain _ _ _ _ _ hj hk⟩

theorem Reach.one {a b : AState} (h : next a = some b) : Reach a b := ⟨1, iterA_one _ _ h⟩

/-- Runs on seams (top first) over the run `v` at the left end. -/
def stk : List Nat → Nat → List (Nat × Sep)
  | [], v => [(v, .bot)]
  | r :: t, v => (r, .seam) :: stk t v

/-- The same stack with `d` pairs taken from its top run. -/
def stkd : List Nat → Nat → Nat → List (Nat × Sep)
  | [], d, v => [(v - d, .bot)]
  | r :: t, d, v => (r - d, .seam) :: stk t v

/-- The same stack with one more pair in its top run: the shape an opening needs. -/
def stkS : List Nat → Nat → List (Nat × Sep)
  | [], v => [(v + 1, .bot)]
  | r :: t, v => (r + 1, .seam) :: stk t v

theorem stkS_pop (G : List Nat) (v : Nat) : ∃ n sp S, stkS G v = (n + 1, sp) :: S ∧ stk G v = (n, sp) :: S := by
  cases G with
  | nil => exact ⟨v, .bot, [], rfl, rfl⟩
  | cons r t => exact ⟨r, .seam, stk t v, rfl, rfl⟩

/-- The blocks at the end of the round when the frame is on blocks `(x + 1) :: (y + 1) :: B` over the stack `G`, `v`
with `d` pairs to take from the top run; `none` when a run is too short for the plain rules. -/
def gun : List Nat → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], d, v, x, y, B =>
    if d ≤ v then some ((x + 1 + (v - d + 1) / 2) :: (y + 1 + (3 * ((v - d) / 2) + 3)) :: B) else none
  | r :: t, d, v, x, y, B =>
    if d ≤ r then
      (if (r - d) % 2 = 1 then gun t 1 v (x + (r - d) / 2 + 2) (y + 3 * ((r - d) / 2) + 3) B
       else gun t 2 v 0 (x + (r - d) / 2 + 3) ((y + 3 * ((r - d) / 2) + 1) :: B))
    else none

theorem gun_pop (k : Nat) (t : List Nat) (v x y : Nat) (B R : List Nat) (h : gun t k v x y B = some R) :
    ∃ n sp S, stk t v = (n + k, sp) :: S ∧ stkd t k v = (n, sp) :: S := by
  cases t with
  | nil =>
    unfold gun at h
    by_cases c : k ≤ v
    · exact ⟨v - k, .bot, [], by simp [stk]; omega, rfl⟩
    · simp [c] at h
  | cons r t =>
    unfold gun at h
    by_cases c : k ≤ r
    · exact ⟨r - k, .seam, stk t v, by simp [stk]; omega, rfl⟩
    · simp [c] at h

theorem gun_sound : ∀ (G : List Nat) (d v x y : Nat) (B R : List Nat), gun G d v x y B = some R →
    Reach ⟨stkd G d v, true, (x + 1) :: (y + 1) :: B⟩ ⟨[], false, R⟩ := by
  intro G
  induction G with
  | nil =>
    intro d v x y B R h
    unfold gun at h
    by_cases c : d ≤ v
    · simp only [c, ↓reduceIte] at h
      rw [← Option.some.inj h]
      obtain ⟨w, hv | hv⟩ : ∃ w, v - d = 2 * w ∨ v - d = 2 * w + 1 := ⟨(v - d) / 2, by omega⟩
      · have s0 := pops0 .bot [] B w 0 x y
        have e : next ⟨[(0, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ =
            some ⟨[], false, (x + 1 + (v - d + 1) / 2) :: (y + 1 + (3 * ((v - d) / 2) + 3)) :: B⟩ := by
          have e0 : next ⟨[(0, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ = some _ := rfl
          have a1 : (⟨[(0, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ : AState) = ⟨[(0, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ := by
            (try simp) <;> omega
          rw [a1, e0, hv]; simp; omega
        have a0 : (⟨stkd [] d v, true, (x + 1) :: (y + 1) :: B⟩ : AState) = ⟨[(0 + 2 * w, .bot)], true, (x + 1) :: (y + 1) :: B⟩ := by
          simp [stkd]; omega
        rw [a0]
        exact Reach.trans ⟨w, s0⟩ (Reach.one e)
      · have s0 := pops0 .bot [] B w 1 x y
        have e : next ⟨[(1, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ =
            some ⟨[], false, (x + 1 + (v - d + 1) / 2) :: (y + 1 + (3 * ((v - d) / 2) + 3)) :: B⟩ := by
          have e0 : next ⟨[(1, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ = some _ := rfl
          have a1 : (⟨[(1, .bot)], true, (x + 1 + w) :: (y + 1 + 3 * w) :: B⟩ : AState) = ⟨[(1, .bot)], true, (x + w + 1) :: (y + 3 * w + 1) :: B⟩ := by
            (try simp) <;> omega
          rw [a1, e0, hv]; simp; omega
        have a0 : (⟨stkd [] d v, true, (x + 1) :: (y + 1) :: B⟩ : AState) = ⟨[(1 + 2 * w, .bot)], true, (x + 1) :: (y + 1) :: B⟩ := by
          simp [stkd]; omega
        rw [a0]
        exact Reach.trans ⟨w, s0⟩ (Reach.one e)
    · simp [c] at h
  | cons r t ih =>
    intro d v x y B R h
    unfold gun at h
    by_cases c : d ≤ r
    · simp only [c, ↓reduceIte] at h
      by_cases co : (r - d) % 2 = 1
      · simp only [co, ↓reduceIte] at h
        obtain ⟨j, hj⟩ : ∃ j, r - d = 2 * j + 1 := ⟨(r - d) / 2, by omega⟩
        have hj2 : (r - d) / 2 = j := by omega
        rw [hj2] at h
        obtain ⟨n, sp, S, h1, h2⟩ := gun_pop 1 _ _ _ _ _ _ h
        have s0 := pops0 .seam (stk t v) B j 1 x y
        have e : next ⟨(1, .seam) :: stk t v, true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ =
            some ⟨stkd t 1 v, true, (x + j + 2 + 1) :: (y + 3 * j + 3 + 1) :: B⟩ := by
          rw [h1, h2]
          have a1 : (⟨(1, .seam) :: (n + 1, sp) :: S, true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ : AState) =
              ⟨(1, .seam) :: (n + 1, sp) :: S, true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ := by
            (try simp) <;> omega
          have e0 : next ⟨(1, .seam) :: (n + 1, sp) :: S, true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ = some _ := rfl
          rw [a1, e0]
        have a0 : (⟨stkd (r :: t) d v, true, (x + 1) :: (y + 1) :: B⟩ : AState) =
            ⟨(1 + 2 * j, .seam) :: stk t v, true, (x + 1) :: (y + 1) :: B⟩ := by
          simp [stkd]; omega
        rw [a0]
        exact Reach.trans ⟨j, s0⟩ (Reach.trans (Reach.one e) (ih _ _ _ _ _ _ h))
      · simp only [co, ↓reduceIte] at h
        obtain ⟨j, hj⟩ : ∃ j, r - d = 2 * j := ⟨(r - d) / 2, by omega⟩
        have hj2 : (r - d) / 2 = j := by omega
        rw [hj2] at h
        obtain ⟨n, sp, S, h1, h2⟩ := gun_pop 2 _ _ _ _ _ _ h
        have s0 := pops0 .seam (stk t v) B j 0 x y
        have e : next ⟨(0, .seam) :: stk t v, true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ =
            some ⟨stkd t 2 v, true, (0 + 1) :: (x + j + 3 + 1) :: (y + 3 * j + 1) :: B⟩ := by
          rw [h1, h2]
          have a1 : (⟨(0, .seam) :: (n + 2, sp) :: S, true, (x + 1 + j) :: (y + 1 + 3 * j) :: B⟩ : AState) =
              ⟨(0, .seam) :: (n + 2, sp) :: S, true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ := by
            (try simp) <;> omega
          have e0 : next ⟨(0, .seam) :: (n + 2, sp) :: S, true, (x + j + 1) :: (y + 3 * j + 1) :: B⟩ = some _ := rfl
          rw [a1, e0]
        have a0 : (⟨stkd (r :: t) d v, true, (x + 1) :: (y + 1) :: B⟩ : AState) =
            ⟨(0 + 2 * j, .seam) :: stk t v, true, (x + 1) :: (y + 1) :: B⟩ := by
          simp [stkd]; omega
        rw [a0]
        exact Reach.trans ⟨j, s0⟩ (Reach.trans (Reach.one e) (ih _ _ _ _ _ _ h))
    · simp [c] at h

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem next_open (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (b : Nat) (B : List Nat) :
    next ⟨(n + 1, sp) :: S, false, (b + 1) :: B⟩ = sweepA 1 .seam ((n, sp) :: S) (b + 1) B := by
  rcases n with _ | _ | n <;> cases sp <;> first | rfl | (rcases S with _ | ⟨⟨_ | _ | m, _ | _ | _⟩, S⟩ <;> first | rfl | (rcases S with _ | ⟨⟨_ | _ | _ | _ | _ | m', _ | _ | _⟩, S⟩ <;> rfl))

/-- Kind P on a first block `4k + 5`. -/
theorem openP1 (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (k : Nat) :
    next ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 9]⟩ =
      some ⟨(6 * k + 1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [1, 6]⟩ := by
    have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 9]⟩ = sweepA 1 .seam ((n, sp) :: S) (4 * k + 4 + 1) [12 * k + 9] := next_open _ _ _ _ _
    rw [e]
    have h0 : (4 * k + 4 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 9 := by omega
    have h2 : ¬ (12 * k + 9 - 1) % 2 = 1 := by omega
    have h3 : 4 ≤ 1 + (12 * k + 9 - 1) / 2 := by omega
    simp only [sweepA, bump3, h0, h1, h2, h3, ↓reduceIte]
    first | done | ((try simp) <;> omega)

/-- Kind Q on a first block `4k + 3`. -/
theorem openQ3 (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (k : Nat) :
    next ⟨(n + 1, sp) :: S, false, [4 * k + 2 + 1, 12 * k + 12]⟩ =
      some ⟨(6 * k + 5, .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [3, 3]⟩ := by
    have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 2 + 1, 12 * k + 12]⟩ = sweepA 1 .seam ((n, sp) :: S) (4 * k + 2 + 1) [12 * k + 12] := next_open _ _ _ _ _
    rw [e]
    have h0 : (4 * k + 2 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 12 := by omega
    have h2 : (12 * k + 12 - 1) % 2 = 1 := by omega
    have h3 : 1 ≤ 1 + (12 * k + 12 - 1) / 2 := by omega
    simp only [sweepA, bump3, h0, h1, h2, h3, ↓reduceIte]
    first | done | ((try simp) <;> omega)

/-- Kind P on a first block `4k + 7`. -/
theorem openP3 (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (k : Nat) :
    next ⟨(n + 1, sp) :: S, false, [4 * k + 6 + 1, 12 * k + 15]⟩ =
      some ⟨(6 * k + 4, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [1, 6]⟩ := by
    have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 6 + 1, 12 * k + 15]⟩ = sweepA 1 .seam ((n, sp) :: S) (4 * k + 6 + 1) [12 * k + 15] := next_open _ _ _ _ _
    rw [e]
    have h0 : (4 * k + 6 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 15 := by omega
    have h2 : ¬ (12 * k + 15 - 1) % 2 = 1 := by omega
    have h3 : 4 ≤ 1 + (12 * k + 15 - 1) / 2 := by omega
    simp only [sweepA, bump3, h0, h1, h2, h3, ↓reduceIte]
    first | done | ((try simp) <;> omega)

/-- Kind Q on a first block `4k + 5`. -/
theorem openQ1 (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (k : Nat) :
    next ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 18]⟩ =
      some ⟨(6 * k + 8, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3, 3]⟩ := by
    have e : next ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 18]⟩ = sweepA 1 .seam ((n, sp) :: S) (4 * k + 4 + 1) [12 * k + 18] := next_open _ _ _ _ _
    rw [e]
    have h0 : (4 * k + 4 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ 12 * k + 18 := by omega
    have h2 : (12 * k + 18 - 1) % 2 = 1 := by omega
    have h3 : 1 ≤ 1 + (12 * k + 18 - 1) / 2 := by omega
    simp only [sweepA, bump3, h0, h1, h2, h3, ↓reduceIte]
    first | done | ((try simp) <;> omega)

/-- An even first block `2h + 2`: the opening lands on the second block at once. -/
theorem openE (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (h y : Nat) :
    next ⟨(n + 1, sp) :: S, false, [2 * h + 1 + 1, y + 1]⟩ =
      some ⟨(h, .seam) :: (n, sp) :: S, true, [y + 1, 3]⟩ := by
    rw [next_open]
    have h0 : ¬ (2 * h + 1 + 1) % 2 = 1 := by omega
    have h1 : 1 ≤ y + 1 := by omega
    have h2 : 2 ≤ 1 + (2 * h + 1 + 1) / 2 := by omega
    simp only [sweepA, bump3, h0, h1, h2, ↓reduceIte]
    first | done | ((try simp) <;> omega)

/-- Kind P, first block `4k + 5`: one level down, to kind Q. -/
theorem descendP (G : List Nat) (v k : Nat) :
    Reach ⟨stkS G v, false, [4 * k + 4 + 1, 12 * k + 9]⟩ ⟨stkS ((2 * k + 2) :: G) v, false, [3 * k + 2, 9 * k + 9]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := stkS_pop G v
  have e := openP1 n sp S k
  have s1 := pops0 .mark ((2 * k + 3, .seam) :: (n, sp) :: S) [] (3 * k) 1 0 5
  have a1 : (⟨(6 * k + 1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [1, 6]⟩ : AState) =
      ⟨(1 + 2 * (3 * k), .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [0 + 1, 5 + 1]⟩ := by
    (try simp) <;> omega
  have e2 : next ⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [0 + 1 + (3 * k), 5 + 1 + 3 * (3 * k)]⟩ =
      some ⟨(2 * k + 3, .seam) :: (n, sp) :: S, false, [3 * k + 2, 9 * k + 9]⟩ := by
    have a : (⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [0 + 1 + (3 * k), 5 + 1 + 3 * (3 * k)]⟩ : AState) =
        ⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 * k + 0 + 1, 9 * k + 5 + 1]⟩ := by
      (try simp) <;> omega
    have e0 : next ⟨(1, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3 * k + 0 + 1, 9 * k + 5 + 1]⟩ = some _ := rfl
    rw [a, e0]; first | done | ((try simp) <;> omega)
  rw [a1] at e
  have a3 : stkS ((2 * k + 2) :: G) v = (2 * k + 3, .seam) :: (n, sp) :: S := by simp [stkS, h2]
  have a4 : (⟨stkS G v, false, [4 * k + 4 + 1, 12 * k + 9]⟩ : AState) = ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 9]⟩ := by
    rw [h1]
  rw [a4, a3]
  exact Reach.trans (Reach.one e) (Reach.trans ⟨3 * k, s1⟩ (Reach.one e2))

/-- Kind Q, first block `4k + 3`: one level down, to kind P. -/
theorem descendQ (G : List Nat) (v k : Nat) :
    Reach ⟨stkS G v, false, [4 * k + 2 + 1, 12 * k + 12]⟩ ⟨stkS ((2 * k + 1) :: G) v, false, [3 * k + 6, 9 * k + 12]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := stkS_pop G v
  have e := openQ3 n sp S k
  have s1 := pops0 .mark ((2 * k + 2, .seam) :: (n, sp) :: S) [] (3 * k + 2) 1 2 2
  have a1 : (⟨(6 * k + 5, .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [3, 3]⟩ : AState) =
      ⟨(1 + 2 * (3 * k + 2), .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [2 + 1, 2 + 1]⟩ := by
    (try simp) <;> omega
  have e2 : next ⟨(1, .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [2 + 1 + (3 * k + 2), 2 + 1 + 3 * (3 * k + 2)]⟩ =
      some ⟨(2 * k + 2, .seam) :: (n, sp) :: S, false, [3 * k + 6, 9 * k + 12]⟩ := by
    have a : (⟨(1, .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [2 + 1 + (3 * k + 2), 2 + 1 + 3 * (3 * k + 2)]⟩ : AState) =
        ⟨(1, .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [3 * k + 4 + 1, 9 * k + 8 + 1]⟩ := by
      (try simp) <;> omega
    have e0 : next ⟨(1, .mark) :: (2 * k + 2, .seam) :: (n, sp) :: S, true, [3 * k + 4 + 1, 9 * k + 8 + 1]⟩ = some _ := rfl
    rw [a, e0]; first | done | ((try simp) <;> omega)
  rw [a1] at e
  have a3 : stkS ((2 * k + 1) :: G) v = (2 * k + 2, .seam) :: (n, sp) :: S := by simp [stkS, h2]
  have a4 : (⟨stkS G v, false, [4 * k + 2 + 1, 12 * k + 12]⟩ : AState) = ⟨(n + 1, sp) :: S, false, [4 * k + 2 + 1, 12 * k + 12]⟩ := by
    rw [h1]
  rw [a4, a3]
  exact Reach.trans (Reach.one e) (Reach.trans ⟨3 * k + 2, s1⟩ (Reach.one e2))

/-- Kind P, first block `4k + 7`: the mark run is used up and the stack is ready to unwind. -/
theorem endP3 (G : List Nat) (v k : Nat) :
    Reach ⟨stkS G v, false, [4 * k + 6 + 1, 12 * k + 15]⟩ ⟨stkd ((2 * k + 3) :: G) 0 v, true, [3 * k + 2 + 1, 9 * k + 14 + 1]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := stkS_pop G v
  have e := openP3 n sp S k
  have s1 := pops0 .mark ((2 * k + 4, .seam) :: (n, sp) :: S) [] (3 * k + 2) 0 0 5
  have a1 : (⟨(6 * k + 4, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [1, 6]⟩ : AState) =
      ⟨(0 + 2 * (3 * k + 2), .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [0 + 1, 5 + 1]⟩ := by
    (try simp) <;> omega
  have e2 : next ⟨(0, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [0 + 1 + (3 * k + 2), 5 + 1 + 3 * (3 * k + 2)]⟩ =
      some ⟨(2 * k + 3, .seam) :: (n, sp) :: S, true, [3 * k + 2 + 1, 9 * k + 14 + 1]⟩ := by
    have a : (⟨(0, .mark) :: (2 * k + 4, .seam) :: (n, sp) :: S, true, [0 + 1 + (3 * k + 2), 5 + 1 + 3 * (3 * k + 2)]⟩ : AState) =
        ⟨(0, .mark) :: (2 * k + 3 + 1, .seam) :: (n, sp) :: S, true, [3 * k + 2 + 1, 9 * k + 11 + 1]⟩ := by
      (try simp) <;> omega
    have e0 : next ⟨(0, .mark) :: (2 * k + 3 + 1, .seam) :: (n, sp) :: S, true, [3 * k + 2 + 1, 9 * k + 11 + 1]⟩ = some _ := rfl
    rw [a, e0]; first | done | ((try simp) <;> omega)
  rw [a1] at e
  have a3 : stkd ((2 * k + 3) :: G) 0 v = (2 * k + 3, .seam) :: (n, sp) :: S := by simp [stkd, h2]
  have a4 : (⟨stkS G v, false, [4 * k + 6 + 1, 12 * k + 15]⟩ : AState) = ⟨(n + 1, sp) :: S, false, [4 * k + 6 + 1, 12 * k + 15]⟩ := by
    rw [h1]
  rw [a4, a3]
  exact Reach.trans (Reach.one e) (Reach.trans ⟨3 * k + 2, s1⟩ (Reach.one e2))

/-- Kind Q, first block `4k + 5`: the same. -/
theorem endQ1 (G : List Nat) (v k : Nat) :
    Reach ⟨stkS G v, false, [4 * k + 4 + 1, 12 * k + 18]⟩ ⟨stkd ((2 * k + 2) :: G) 0 v, true, [3 * k + 6 + 1, 9 * k + 17 + 1]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := stkS_pop G v
  have e := openQ1 n sp S k
  have s1 := pops0 .mark ((2 * k + 3, .seam) :: (n, sp) :: S) [] (3 * k + 4) 0 2 2
  have a1 : (⟨(6 * k + 8, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [3, 3]⟩ : AState) =
      ⟨(0 + 2 * (3 * k + 4), .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [2 + 1, 2 + 1]⟩ := by
    (try simp) <;> omega
  have e2 : next ⟨(0, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [2 + 1 + (3 * k + 4), 2 + 1 + 3 * (3 * k + 4)]⟩ =
      some ⟨(2 * k + 2, .seam) :: (n, sp) :: S, true, [3 * k + 6 + 1, 9 * k + 17 + 1]⟩ := by
    have a : (⟨(0, .mark) :: (2 * k + 3, .seam) :: (n, sp) :: S, true, [2 + 1 + (3 * k + 4), 2 + 1 + 3 * (3 * k + 4)]⟩ : AState) =
        ⟨(0, .mark) :: (2 * k + 2 + 1, .seam) :: (n, sp) :: S, true, [3 * k + 6 + 1, 9 * k + 14 + 1]⟩ := by
      (try simp) <;> omega
    have e0 : next ⟨(0, .mark) :: (2 * k + 2 + 1, .seam) :: (n, sp) :: S, true, [3 * k + 6 + 1, 9 * k + 14 + 1]⟩ = some _ := rfl
    rw [a, e0]; first | done | ((try simp) <;> omega)
  rw [a1] at e
  have a3 : stkd ((2 * k + 2) :: G) 0 v = (2 * k + 2, .seam) :: (n, sp) :: S := by simp [stkd, h2]
  have a4 : (⟨stkS G v, false, [4 * k + 4 + 1, 12 * k + 18]⟩ : AState) = ⟨(n + 1, sp) :: S, false, [4 * k + 4 + 1, 12 * k + 18]⟩ := by
    rw [h1]
  rw [a4, a3]
  exact Reach.trans (Reach.one e) (Reach.trans ⟨3 * k + 4, s1⟩ (Reach.one e2))

/-- An even first block `2h + 2`, either kind. -/
theorem endE (G : List Nat) (v h y : Nat) :
    Reach ⟨stkS G v, false, [2 * h + 1 + 1, y + 1]⟩ ⟨stkd (h :: G) 0 v, true, [y + 1, 2 + 1]⟩ := by
  obtain ⟨n, sp, S, h1, h2⟩ := stkS_pop G v
  have e := openE n sp S h y
  have a3 : stkd (h :: G) 0 v = (h, .seam) :: (n, sp) :: S := by simp [stkd, h2]
  rw [h1, a3]
  exact Reach.one e

/-- The end of a round that has reached a quarter round of kind P (`p = true`: blocks `[a, 3a - 6]`) or Q (`[a, 3a + 3]`)
over the stack `stkS G v`: all blocks of the next round start.  `fuel` levels at most. -/
def deepEnd : Nat → Bool → Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | f + 1, p, a, G, v =>
    if a % 2 = 0 then (if 4 ≤ a then gun ((a - 2) / 2 :: G) 0 v (if p then 3 * a - 7 else 3 * a + 2) 2 [] else none)
    else if p then
      (if a % 4 = 1 then (if 5 ≤ a then deepEnd f false ((3 * a - 7) / 4) ((a - 1) / 2 :: G) v else none)
       else (if 7 ≤ a then gun ((a - 1) / 2 :: G) 0 v ((3 * a - 13) / 4) ((9 * a - 7) / 4) [] else none))
    else
      (if a % 4 = 3 then deepEnd f true ((3 * a + 15) / 4) ((a - 1) / 2 :: G) v
       else (if 5 ≤ a then gun ((a - 1) / 2 :: G) 0 v ((3 * a + 9) / 4) ((9 * a + 23) / 4) [] else none))

/-- Any number of levels down and back. -/
theorem deep_round : ∀ (f : Nat) (p : Bool) (a : Nat) (G : List Nat) (v : Nat) (R : List Nat),
    deepEnd f p a G v = some R →
    Reach ⟨stkS G v, false, [a, if p then 3 * a - 6 else 3 * a + 3]⟩ ⟨[], false, R⟩ := by
  intro f
  induction f with
  | zero => intro p a G v R h; simp [deepEnd] at h
  | succ f ih =>
    intro p a G v R h
    unfold deepEnd at h
    by_cases ce : a % 2 = 0
    · simp only [ce, ↓reduceIte] at h
      by_cases c4 : 4 ≤ a
      · simp only [c4, ↓reduceIte] at h
        obtain ⟨hh, rfl⟩ : ∃ hh, a = 2 * hh + 1 + 1 := ⟨(a - 2) / 2, by omega⟩
        have a2 : (2 * hh + 1 + 1 - 2) / 2 = hh := by omega
        rw [a2] at h
        have g := gun_sound _ _ _ _ _ _ _ h
        cases p with
        | true =>
          simp only [↓reduceIte] at g ⊢
          have a5 : 3 * (2 * hh + 1 + 1) - 6 = 3 * (2 * hh + 1 + 1) - 7 + 1 := by omega
          rw [a5]
          exact Reach.trans (endE G v hh _) g
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at g ⊢
          exact Reach.trans (endE G v hh _) g
      · simp only [c4, ↓reduceIte] at h; cases h
    · simp only [ce, ↓reduceIte] at h
      cases p with
      | true =>
        simp only [↓reduceIte] at h ⊢
        by_cases c1 : a % 4 = 1
        · simp only [c1, ↓reduceIte] at h
          by_cases c5 : 5 ≤ a
          · simp only [c5, ↓reduceIte] at h
            obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 4 + 1 := ⟨(a - 5) / 4, by omega⟩
            have b1 : (3 * (4 * k + 4 + 1) - 7) / 4 = 3 * k + 2 := by omega
            have b2 : (4 * k + 4 + 1 - 1) / 2 = 2 * k + 2 := by omega
            rw [b1, b2] at h
            have r := ih _ _ _ _ _ h
            simp only [Bool.false_eq_true, ↓reduceIte] at r
            have b3 : 3 * (3 * k + 2) + 3 = 9 * k + 9 := by omega
            have b4 : 3 * (4 * k + 4 + 1) - 6 = 12 * k + 9 := by omega
            rw [b3] at r; rw [b4]
            exact Reach.trans (descendP G v k) r
          · simp only [c5, ↓reduceIte] at h; cases h
        · simp only [c1, ↓reduceIte] at h
          by_cases c7 : 7 ≤ a
          · simp only [c7, ↓reduceIte] at h
            obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 6 + 1 := ⟨(a - 7) / 4, by omega⟩
            have b1 : (3 * (4 * k + 6 + 1) - 13) / 4 = 3 * k + 2 := by omega
            have b2 : (4 * k + 6 + 1 - 1) / 2 = 2 * k + 3 := by omega
            have b5 : (9 * (4 * k + 6 + 1) - 7) / 4 = 9 * k + 14 := by omega
            rw [b1, b2, b5] at h
            have g := gun_sound _ _ _ _ _ _ _ h
            have b4 : 3 * (4 * k + 6 + 1) - 6 = 12 * k + 15 := by omega
            rw [b4]
            exact Reach.trans (endP3 G v k) g
          · simp only [c7, ↓reduceIte] at h; cases h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases c3 : a % 4 = 3
        · simp only [c3, ↓reduceIte] at h
          obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 + 1 := ⟨(a - 3) / 4, by omega⟩
          have b1 : (3 * (4 * k + 2 + 1) + 15) / 4 = 3 * k + 6 := by omega
          have b2 : (4 * k + 2 + 1 - 1) / 2 = 2 * k + 1 := by omega
          rw [b1, b2] at h
          have r := ih _ _ _ _ _ h
          simp only [↓reduceIte] at r
          have b3 : 3 * (3 * k + 6) - 6 = 9 * k + 12 := by omega
          have b4 : 3 * (4 * k + 2 + 1) + 3 = 12 * k + 12 := by omega
          rw [b3] at r; rw [b4]
          exact Reach.trans (descendQ G v k) r
        · simp only [c3, ↓reduceIte] at h
          by_cases c5 : 5 ≤ a
          · simp only [c5, ↓reduceIte] at h
            obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 4 + 1 := ⟨(a - 5) / 4, by omega⟩
            have b1 : (3 * (4 * k + 4 + 1) + 9) / 4 = 3 * k + 6 := by omega
            have b2 : (4 * k + 4 + 1 - 1) / 2 = 2 * k + 2 := by omega
            have b5 : (9 * (4 * k + 4 + 1) + 23) / 4 = 9 * k + 17 := by omega
            rw [b1, b2, b5] at h
            have g := gun_sound _ _ _ _ _ _ _ h
            have b4 : 3 * (4 * k + 4 + 1) + 3 = 12 * k + 18 := by omega
            rw [b4]
            exact Reach.trans (endQ1 G v k) g
          · simp only [c5, ↓reduceIte] at h; cases h

/-! The first quarter of a round (generated by `tools/py/g13/atm/deepstart.py 0`). -/

/-- The first quarter of a round from `[b, c]` with b = 1 mod 4 (from 1) and c = 0 mod 4 (from 8). -/
theorem deep_start1_c0 (q m : Nat) :
    iterA ((1) + ((m + 1) + ((1)))) ⟨[], false, [4 * q + 1, 4 * m + 8]⟩ = some ⟨[(2 * q + 1, .bot)], false, [m + 5, 3 * m + 9]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 1, 4 * m + 8]⟩ = some ⟨[(2 * m + 3, .mark), (2 * q + 1, .bot)], true, [3, 3]⟩ := by
    have a1 : (⟨[], false, [4 * q + 1, 4 * m + 8]⟩ : AState) = ⟨[], false, [4 * q + 1, 4 * m + 8]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 1, 4 * m + 8]⟩ = some ⟨[(2 * m + 3, .mark), (2 * q + 1, .bot)], true, [3, 3]⟩ := by
      have h0 : (4 * q + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 4 * m + 8 := by omega
      have h2 : 2 ≤ 4 * m + 8 := by omega
      have h3 : (4 * m + 8 - 1) % 2 = 1 := by omega
      have h4 : 1 ≤ 1 + (4 * m + 8 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (m + 1) ⟨[(2 * m + 3, .mark), (2 * q + 1, .bot)], true, [3, 3]⟩ = some ⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 4, 3 * m + 6]⟩ := by
    have a1 : (⟨[(2 * m + 3, .mark), (2 * q + 1, .bot)], true, [3, 3]⟩ : AState) = ⟨[(1 + 2 * (m + 1), .mark), (2 * q + 1, .bot)], true, [2 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 1, .bot)], true, [2 + 1 + (m + 1), 2 + 1 + 3 * (m + 1)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 4, 3 * m + 6]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 4, 3 * m + 6]⟩ = some ⟨[(2 * q + 1, .bot)], false, [m + 5, 3 * m + 9]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 4, 3 * m + 6]⟩ : AState) = ⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 3 + 1, 3 * m + 5 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 3 + 1, 3 * m + 5 + 1]⟩ = some ⟨[(2 * q + 1, .bot)], false, [m + 5, 3 * m + 9]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 1, .bot)], true, [m + 3 + 1, 3 * m + 5 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (s2))

/-- The first quarter of a round from `[b, c]` with b = 1 mod 4 (from 1) and c = 13 mod 16 (from 13). -/
theorem deep_start1_c13 (q m : Nat) :
    iterA ((1) + ((4 * m + 1) + ((1)))) ⟨[], false, [4 * q + 1, 16 * m + 13]⟩ = some ⟨[(2 * q + 1, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 1, 16 * m + 13]⟩ = some ⟨[(8 * m + 3, .mark), (2 * q + 1, .bot)], true, [1, 6]⟩ := by
    have a1 : (⟨[], false, [4 * q + 1, 16 * m + 13]⟩ : AState) = ⟨[], false, [4 * q + 1, 16 * m + 13]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 1, 16 * m + 13]⟩ = some ⟨[(8 * m + 3, .mark), (2 * q + 1, .bot)], true, [1, 6]⟩ := by
      have h0 : (4 * q + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 16 * m + 13 := by omega
      have h2 : 2 ≤ 16 * m + 13 := by omega
      have h3 : ¬ (16 * m + 13 - 1) % 2 = 1 := by omega
      have h4 : 4 ≤ 1 + (16 * m + 13 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (4 * m + 1) ⟨[(8 * m + 3, .mark), (2 * q + 1, .bot)], true, [1, 6]⟩ = some ⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ := by
    have a1 : (⟨[(8 * m + 3, .mark), (2 * q + 1, .bot)], true, [1, 6]⟩ : AState) = ⟨[(1 + 2 * (4 * m + 1), .mark), (2 * q + 1, .bot)], true, [0 + 1, 5 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 1, .bot)], true, [0 + 1 + (4 * m + 1), 5 + 1 + 3 * (4 * m + 1)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ = some ⟨[(2 * q + 1, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ : AState) = ⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 1 + 1, 12 * m + 8 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 1 + 1, 12 * m + 8 + 1]⟩ = some ⟨[(2 * q + 1, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 1, .bot)], true, [4 * m + 1 + 1, 12 * m + 8 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (s2))

/-- The first quarter of a round from `[b, c]` with b = 3 mod 4 (from 3) and c = 0 mod 4 (from 8). -/
theorem deep_start3_c0 (q m : Nat) :
    iterA ((1) + ((m + 1) + ((1)))) ⟨[], false, [4 * q + 3, 4 * m + 8]⟩ = some ⟨[(2 * q + 2, .bot)], false, [m + 5, 3 * m + 9]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 3, 4 * m + 8]⟩ = some ⟨[(2 * m + 3, .mark), (2 * q + 2, .bot)], true, [3, 3]⟩ := by
    have a1 : (⟨[], false, [4 * q + 3, 4 * m + 8]⟩ : AState) = ⟨[], false, [4 * q + 2 + 1, 4 * m + 8]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 2 + 1, 4 * m + 8]⟩ = some ⟨[(2 * m + 3, .mark), (2 * q + 2, .bot)], true, [3, 3]⟩ := by
      have h0 : (4 * q + 2 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 4 * m + 8 := by omega
      have h2 : 2 ≤ 4 * m + 8 := by omega
      have h3 : (4 * m + 8 - 1) % 2 = 1 := by omega
      have h4 : 1 ≤ 1 + (4 * m + 8 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (m + 1) ⟨[(2 * m + 3, .mark), (2 * q + 2, .bot)], true, [3, 3]⟩ = some ⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 4, 3 * m + 6]⟩ := by
    have a1 : (⟨[(2 * m + 3, .mark), (2 * q + 2, .bot)], true, [3, 3]⟩ : AState) = ⟨[(1 + 2 * (m + 1), .mark), (2 * q + 2, .bot)], true, [2 + 1, 2 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [2 + 1 + (m + 1), 2 + 1 + 3 * (m + 1)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 4, 3 * m + 6]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 4, 3 * m + 6]⟩ = some ⟨[(2 * q + 2, .bot)], false, [m + 5, 3 * m + 9]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 4, 3 * m + 6]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 3 + 1, 3 * m + 5 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 3 + 1, 3 * m + 5 + 1]⟩ = some ⟨[(2 * q + 2, .bot)], false, [m + 5, 3 * m + 9]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [m + 3 + 1, 3 * m + 5 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (s2))

/-- The first quarter of a round from `[b, c]` with b = 3 mod 4 (from 3) and c = 13 mod 16 (from 13). -/
theorem deep_start3_c13 (q m : Nat) :
    iterA ((1) + ((4 * m + 1) + ((1)))) ⟨[], false, [4 * q + 3, 16 * m + 13]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ := by
  have s0 : iterA (1) ⟨[], false, [4 * q + 3, 16 * m + 13]⟩ = some ⟨[(8 * m + 3, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ := by
    have a1 : (⟨[], false, [4 * q + 3, 16 * m + 13]⟩ : AState) = ⟨[], false, [4 * q + 2 + 1, 16 * m + 13]⟩ := by (try simp) <;> omega
    have e : next ⟨[], false, [4 * q + 2 + 1, 16 * m + 13]⟩ = some ⟨[(8 * m + 3, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ := by
      have h0 : (4 * q + 2 + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 16 * m + 13 := by omega
      have h2 : 2 ≤ 16 * m + 13 := by omega
      have h3 : ¬ (16 * m + 13 - 1) % 2 = 1 := by omega
      have h4 : 4 ≤ 1 + (16 * m + 13 - 1) / 2 := by omega
      show sweepA _ _ _ _ _ = _
      simp only [sweepA, bump3, h0, h1, h2, h3, h4, ↓reduceIte]
      first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  have s1 : iterA (4 * m + 1) ⟨[(8 * m + 3, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ = some ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ := by
    have a1 : (⟨[(8 * m + 3, .mark), (2 * q + 2, .bot)], true, [1, 6]⟩ : AState) = ⟨[(1 + 2 * (4 * m + 1), .mark), (2 * q + 2, .bot)], true, [0 + 1, 5 + 1]⟩ := by (try simp) <;> omega
    have a2 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [0 + 1 + (4 * m + 1), 5 + 1 + 3 * (4 * m + 1)]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ := by (try simp) <;> omega
    rw [a1, pops0, a2]
  have s2 : iterA (1) ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ := by
    have a1 : (⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 2, 12 * m + 9]⟩ : AState) = ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 1 + 1, 12 * m + 8 + 1]⟩ := by (try simp) <;> omega
    have e : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 1 + 1, 12 * m + 8 + 1]⟩ = some ⟨[(2 * q + 2, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ := by
      have e0 : next ⟨[(1, .mark), (2 * q + 2, .bot)], true, [4 * m + 1 + 1, 12 * m + 8 + 1]⟩ = some _ := rfl
      rw [e0]; first | done | ((try simp) <;> omega)
    rw [a1]; exact iterA_one _ _ e
  exact iterA_chain _ _ _ _ _ s0 (iterA_chain _ _ _ _ _ s1 (s2))

/-- Round starts `[4q + 1, 4m + 8]` (every second block that is 0 mod 4, from 8): the round ends with the blocks
`deepEnd` computes, at any depth. -/
theorem deep1_c0 (q m f : Nat) (R : List Nat) (h : deepEnd f true (m + 5) [] (2 * q) = some R) :
    Reach ⟨[], false, [4 * q + 1, 4 * m + 8]⟩ ⟨[], false, R⟩ := by
  have s := deep_start1_c0 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * q + 1, .bot)], false, [m + 5, 3 * m + 9]⟩ : AState) =
      ⟨stkS [] (2 * q), false, [m + 5, if true then 3 * (m + 5) - 6 else 3 * (m + 5) + 3]⟩ := by simp [stkS]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

theorem deep3_c0 (q m f : Nat) (R : List Nat) (h : deepEnd f true (m + 5) [] (2 * q + 1) = some R) :
    Reach ⟨[], false, [4 * q + 3, 4 * m + 8]⟩ ⟨[], false, R⟩ := by
  have s := deep_start3_c0 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * q + 2, .bot)], false, [m + 5, 3 * m + 9]⟩ : AState) =
      ⟨stkS [] (2 * q + 1), false, [m + 5, if true then 3 * (m + 5) - 6 else 3 * (m + 5) + 3]⟩ := by simp [stkS]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

/-- Round starts `[4q + 1, 16m + 13]` and `[4q + 3, 16m + 13]`. -/
theorem deep1_c13 (q m f : Nat) (R : List Nat) (h : deepEnd f false (4 * m + 3) [] (2 * q) = some R) :
    Reach ⟨[], false, [4 * q + 1, 16 * m + 13]⟩ ⟨[], false, R⟩ := by
  have s := deep_start1_c13 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * q + 1, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ : AState) =
      ⟨stkS [] (2 * q), false, [4 * m + 3, if false then 3 * (4 * m + 3) - 6 else 3 * (4 * m + 3) + 3]⟩ := by simp [stkS]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

theorem deep3_c13 (q m f : Nat) (R : List Nat) (h : deepEnd f false (4 * m + 3) [] (2 * q + 1) = some R) :
    Reach ⟨[], false, [4 * q + 3, 16 * m + 13]⟩ ⟨[], false, R⟩ := by
  have s := deep_start3_c13 q m
  have r := deep_round _ _ _ _ _ _ h
  have a : (⟨[(2 * q + 2, .bot)], false, [4 * m + 3, 12 * m + 12]⟩ : AState) =
      ⟨stkS [] (2 * q + 1), false, [4 * m + 3, if false then 3 * (4 * m + 3) - 6 else 3 * (4 * m + 3) + 3]⟩ := by simp [stkS]; omega
  rw [a] at s
  exact Reach.trans ⟨_, s⟩ r

/-- Examples from the two classes that no modulus closes: `[9, 120]`, `[9, 1144]` (c = 120 mod 256) and `[9, 157]`. -/
example : Reach ⟨[], false, [9, 120]⟩ ⟨[], false, [18, 53, 63, 12]⟩ := deep1_c0 2 28 8 _ (by decide)
example : Reach ⟨[], false, [9, 1144]⟩ ⟨[], false, [130, 425, 522, 93]⟩ := deep1_c0 2 284 8 _ (by decide)
example : Reach ⟨[], false, [9, 157]⟩ ⟨[], false, [2, 34, 74, 63, 12]⟩ := deep1_c13 2 9 8 _ (by decide)

/-! Every such round ends: with all runs of the stack at least 2 the function `deepEnd` always gives a value. -/

theorem gun_total : ∀ (G : List Nat) (d v x y : Nat) (B : List Nat), d ≤ 2 → 2 ≤ v → (∀ r ∈ G, 2 ≤ r) →
    ∃ R, gun G d v x y B = some R := by
  intro G
  induction G with
  | nil =>
    intro d v x y B hd hv _
    have c : d ≤ v := by omega
    unfold gun; simp only [c, ↓reduceIte]; exact ⟨_, rfl⟩
  | cons r t ih =>
    intro d v x y B hd hv hG
    have hr : 2 ≤ r := hG r (by simp)
    have ht : ∀ s ∈ t, 2 ≤ s := fun s hs => hG s (by simp [hs])
    have c : d ≤ r := by omega
    unfold gun; simp only [c, ↓reduceIte]
    split
    · exact ih _ _ _ _ _ (by omega) hv ht
    · exact ih _ _ _ _ _ (by omega) hv ht

/-- The top run may be any number when nothing is taken from it. -/
theorem gun_total0 (r : Nat) (G : List Nat) (v x y : Nat) (B : List Nat) (hv : 2 ≤ v) (hG : ∀ r ∈ G, 2 ≤ r) :
    ∃ R, gun (r :: G) 0 v x y B = some R := by
  unfold gun; simp only [Nat.zero_le, ↓reduceIte]
  split
  · exact gun_total _ _ _ _ _ _ (by omega) hv hG
  · exact gun_total _ _ _ _ _ _ (by omega) hv hG

/-- A level of kind Q, given that kind P ends from the first block it leads to. -/
theorem totalQ (a : Nat) (h5 : 4 ≤ a) (G : List Nat) (v : Nat) (hv : 2 ≤ v) (hG : ∀ r ∈ G, 2 ≤ r)
    (hP : a % 4 = 3 → ∀ G' : List Nat, (∀ r ∈ G', 2 ≤ r) → ∃ f R, deepEnd f true ((3 * a + 15) / 4) G' v = some R) :
    ∃ f R, deepEnd f false a G v = some R := by
  by_cases ce : a % 2 = 0
  · obtain ⟨R, h⟩ := gun_total0 ((a - 2) / 2) G v (3 * a + 2) 2 [] hv hG
    refine ⟨1, R, ?_⟩
    unfold deepEnd; simp only [ce, h5, Bool.false_eq_true, ↓reduceIte]; exact h
  · by_cases c3 : a % 4 = 3
    · obtain ⟨f, R, h⟩ := hP c3 ((a - 1) / 2 :: G) (by
        intro r hr; rcases List.mem_cons.mp hr with h | h
        · omega
        · exact hG r h)
      refine ⟨f + 1, R, ?_⟩
      unfold deepEnd; simp only [ce, c3, Bool.false_eq_true, ↓reduceIte]; exact h
    · have c5 : 5 ≤ a := by omega
      obtain ⟨R, h⟩ := gun_total0 ((a - 1) / 2) G v ((3 * a + 9) / 4) ((9 * a + 23) / 4) [] hv hG
      refine ⟨1, R, ?_⟩
      unfold deepEnd; simp only [ce, c3, c5, Bool.false_eq_true, ↓reduceIte]; exact h

/-- Kind P ends from every first block of at least 6: two levels down the first block is `(9a + 39) / 16 < a`. -/
theorem totalP : ∀ (a : Nat), 6 ≤ a → ∀ (G : List Nat) (v : Nat), 2 ≤ v → (∀ r ∈ G, 2 ≤ r) →
    ∃ f R, deepEnd f true a G v = some R := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro h6 G v hv hG
    by_cases ce : a % 2 = 0
    · obtain ⟨R, h⟩ := gun_total0 ((a - 2) / 2) G v (3 * a - 7) 2 [] hv hG
      refine ⟨1, R, ?_⟩
      have c4 : 4 ≤ a := by omega
      unfold deepEnd; simp only [ce, c4, ↓reduceIte]; exact h
    · by_cases c1 : a % 4 = 1
      · have c5 : 5 ≤ a := by omega
        obtain ⟨f, R, h⟩ := totalQ ((3 * a - 7) / 4) (by omega) ((a - 1) / 2 :: G) v hv (by
            intro r hr; rcases List.mem_cons.mp hr with h | h
            · omega
            · exact hG r h)
          (fun _ G' hG' => ih _ (by omega) (by omega) G' v hv hG')
        refine ⟨f + 1, R, ?_⟩
        unfold deepEnd; simp only [ce, c1, c5, ↓reduceIte]; exact h
      · have c7 : 7 ≤ a := by omega
        obtain ⟨R, h⟩ := gun_total0 ((a - 1) / 2) G v ((3 * a - 13) / 4) ((9 * a - 7) / 4) [] hv hG
        refine ⟨1, R, ?_⟩
        unfold deepEnd; simp only [ce, c1, c7, ↓reduceIte]; exact h

/-- For every `b ≥ 5` odd and `c = 0 mod 4` from 12, or `c = 13 mod 16` from 29, the round from `[b, c]` ends. -/
theorem round_ends1_c0 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * (q + 1) + 1, 4 * (m + 1) + 8]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, R, h⟩ := totalP (m + 1 + 5) (by omega) [] (2 * (q + 1)) (by omega) (by simp)
  exact ⟨R, deep1_c0 _ _ f R h⟩

theorem round_ends3_c0 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * (q + 1) + 3, 4 * (m + 1) + 8]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, R, h⟩ := totalP (m + 1 + 5) (by omega) [] (2 * (q + 1) + 1) (by omega) (by simp)
  exact ⟨R, deep3_c0 _ _ f R h⟩

theorem round_ends1_c13 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * (q + 1) + 1, 16 * (m + 1) + 13]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, R, h⟩ := totalQ (4 * (m + 1) + 3) (by omega) [] (2 * (q + 1)) (by omega) (by simp)
    (fun _ G' hG' => totalP _ (by omega) G' _ (by omega) hG')
  exact ⟨R, deep1_c13 _ _ f R h⟩

theorem round_ends3_c13 (q m : Nat) : ∃ R, Reach ⟨[], false, [4 * (q + 1) + 3, 16 * (m + 1) + 13]⟩ ⟨[], false, R⟩ := by
  obtain ⟨f, R, h⟩ := totalQ (4 * (m + 1) + 3) (by omega) [] (2 * (q + 1) + 1) (by omega) (by simp)
    (fun _ G' hG' => totalP _ (by omega) G' _ (by omega) hG')
  exact ⟨R, deep3_c13 _ _ f R h⟩

end H97059
