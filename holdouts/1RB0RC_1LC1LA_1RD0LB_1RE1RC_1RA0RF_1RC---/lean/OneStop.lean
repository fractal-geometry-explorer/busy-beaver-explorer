import Trips

/-!
# Only one event can lead to a stop of the trip game

`Trips.lean` leaves three bad patterns.  Here an invariant on the two lists shows that all three need one earlier event:
state C with an empty open block meets the gaps 1 2 1 (`Trip.Meets`).

The invariant `Trip.Neat`: a gap 1 always lies in front of a gap 2, and neither that 2 nor a gap 4 lies in front of a
gap 3 or 4 (`Gaps`); the blocks have 2 cells or more, and the farthest one 4 or more (`Blocks`).  State F never stands
between a block 4 and a gap 1, and the head never comes back onto a block 4 with a gap 3 or 4 next to it.

`neat_next`: from a neat configuration the next rule exists and leads to a neat configuration, unless the event is there.
`not_halts_of_no_meet` and `four_of_no_meet`: if the event never comes, the machine never halts, for all four starts.
Whether the event ever comes is not decided here.
-/

namespace H156554

open TM

/-- The nearest gap is not a 3 or a 4. -/
def Soft : List Nat → Prop
  | [] => True
  | g :: _ => g ≤ 2

/-- What may follow a gap `g`. -/
def After : Nat → List Nat → Prop
  | 1, 2 :: G => Soft G
  | 1, _ => False
  | 4, G => Soft G
  | _, _ => True

/-- Gaps from 1 to 4, each followed as it should be. -/
def Gaps : List Nat → Prop
  | [] => True
  | g :: G => (1 ≤ g ∧ g ≤ 4) ∧ After g G ∧ Gaps G

/-- Blocks of 2 or more, the farthest one 4 or more. -/
def Blocks : List Nat → Prop
  | [] => True
  | [b] => 4 ≤ b
  | b :: L => 2 ≤ b ∧ Blocks L

/-- The nearest gap is a 1. -/
def One : List Nat → Prop
  | 1 :: _ => True
  | _ => False

/-- The invariant. -/
def Trip.Neat : Trip → Prop
  | .F L G => L ≠ [] ∧ Blocks L ∧ Gaps G ∧ (L.head? = some 4 → ¬ One G)
  | .C L o G => Blocks L ∧ Gaps G ∧ o ≠ 1 ∧ (L = [] → 4 ≤ o ∨ G = []) ∧ (o = 2 → ∀ G', G = 2 :: G' → ¬ One G')
  | .R L b G => Blocks L ∧ Gaps G ∧ (L ≠ [] → 1 ≤ b) ∧ (L = [] → 3 ≤ b ∨ G = []) ∧ (b = 3 → Soft G)

/-- **The one event**: state C with an empty open block at the gaps 1 2 1. -/
def Trip.Meets : Trip → Prop
  | .C _ 0 (1 :: 2 :: 1 :: _) => True
  | _ => False

theorem blocks_cons {b : Nat} {L : List Nat} (hne : L ≠ []) (hb : 2 ≤ b) (h : Blocks L) : Blocks (b :: L) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons c L => exact ⟨hb, h⟩

theorem blocks_big {b : Nat} {L : List Nat} (hb : 4 ≤ b) (h : Blocks L) : Blocks (b :: L) := by
  cases L with
  | nil => exact hb
  | cons c L => exact ⟨by omega, h⟩

theorem blocks_tail {b : Nat} {L : List Nat} (h : Blocks (b :: L)) : Blocks L := by
  cases L with
  | nil => trivial
  | cons c L => exact h.2

theorem blocks_two {b : Nat} {L : List Nat} (h : Blocks (b :: L)) : 2 ≤ b := by
  cases L with
  | nil => exact Nat.le_trans (by decide) h
  | cons c L => exact h.1

/-- The farthest block has 4 or more. -/
theorem blocks_last {b : Nat} {L : List Nat} (h : Blocks (b :: L)) (hL : L = []) : 4 ≤ b := by
  subst hL; exact h

theorem gaps_twos (k : Nat) {G : List Nat} (h : Gaps G) : Gaps (twos k G) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨by omega, trivial, ih⟩

/-- The gaps that a block `3k + 1` leaves. -/
theorem gaps_one {b : Nat} {G : List Nat} (h0 : b % 3 = 0) (hb : 1 ≤ b) (h3 : b = 3 → Soft G) (h : Gaps G) :
    Gaps (1 :: twos (b / 3) G) := by
  refine ⟨by omega, ?_, gaps_twos _ h⟩
  match hk : b / 3 with
  | 0 => omega
  | 1 => exact h3 (by omega)
  | k + 2 => show (2 : Nat) ≤ 2; omega

theorem one_twos {k : Nat} (hk : 1 ≤ k) (G : List Nat) : ¬ One (twos k G) := by
  match k, hk with
  | k + 1, _ => exact fun h => h

/-- **One rule keeps the lists neat, unless the event is there.** -/
theorem neat_next {t : Trip} (h : t.Neat) : t.Meets ∨ ∃ t', next t = some t' ∧ t'.Neat := by
  cases t with
  | F L G =>
    obtain ⟨hne, hL, hG, h4⟩ := h
    match L, G, hne, hL, hG, h4 with
    | [], _, hne, _, _, _ => exact absurd rfl hne
    | 0 :: L, _, _, hL, _, _ => have := blocks_two hL; omega
    | (b + 1) :: L, [], _, hL, _, _ => exact .inr ⟨_, rfl, hL, trivial, by simp, by simp, by simp⟩
    | (b + 1) :: L, 1 :: 2 :: G, _, hL, hG, h4 =>
      have := blocks_two hL
      refine .inr ⟨.R L b (4 :: G), rfl, blocks_tail hL, ⟨by omega, hG.2.1, hG.2.2.2.2⟩, fun _ => by omega,
        fun e => .inl (by have := blocks_last hL e; omega), ?_⟩
      rintro rfl; exact absurd trivial (h4 rfl)
    | (b + 1) :: L, 1 :: [], _, _, hG, _ => exact absurd hG.2.1 id
    | (b + 1) :: L, 1 :: 0 :: _, _, _, hG, _ => exact absurd hG.2.1 id
    | (b + 1) :: L, 1 :: 1 :: _, _, _, hG, _ => exact absurd hG.2.1 id
    | (b + 1) :: L, 1 :: (g + 3) :: _, _, _, hG, _ => exact absurd hG.2.1 id
    | (b + 1) :: L, 0 :: _, _, _, hG, _ => have := hG.1; omega
    | (b + 1) :: L, 2 :: G, _, hL, hG, _ => exact .inr ⟨_, rfl, hL, hG.2.2, by omega, by simp, by omega⟩
    | (b + 1) :: L, 3 :: G, _, hL, hG, _ =>
      exact .inr ⟨_, rfl, by simp, blocks_cons (by simp) (by omega) hL, hG.2.2, by simp⟩
    | (b + 1) :: L, 4 :: G, _, hL, hG, _ =>
      exact .inr ⟨_, rfl, blocks_big (by omega) hL, hG.2.2, by omega, by simp, by omega⟩
    | (b + 1) :: L, (g + 5) :: _, _, _, hG, _ => have := hG.1; omega
  | C L o G =>
    obtain ⟨hL, hG, h1, hE, h2⟩ := h
    match G, hG, hE, h2 with
    | [], _, _, _ => exact .inr ⟨_, rfl, hL, trivial, fun _ => by omega, by simp, by simp [Soft]⟩
    | 0 :: _, hG, _, _ => have := hG.1; omega
    | 1 :: G, hG, hE, _ =>
      by_cases hm : (Trip.C L o (1 :: G)).Meets
      · exact .inl hm
      · refine .inr ⟨_, rfl, hL, hG.2.2, by omega, fun e => .inl ?_, ?_⟩
        · rcases hE e with h | h
          · omega
          · cases h
        · intro ho G' e h
          obtain rfl : o = 0 := by omega
          subst e
          match G', h with
          | 1 :: _, _ => exact hm trivial
    | 2 :: G, hG, hE, h2 =>
      have hb : Blocks ((o + 2) :: L) := by
        by_cases e : L = []
        · rcases hE e with h | h
          · exact blocks_big (by omega) hL
          · cases h
        · exact blocks_cons e (by omega) hL
      refine .inr ⟨_, rfl, by simp, hb, hG.2.2, fun e => h2 ?_ G rfl⟩
      simpa using e
    | 3 :: G, hG, hE, _ =>
      have hb : Blocks ((o + 3) :: L) := by
        by_cases e : L = []
        · rcases hE e with h | h
          · exact blocks_big (by omega) hL
          · cases h
        · exact blocks_cons e (by omega) hL
      exact .inr ⟨_, rfl, hb, hG.2.2, by omega, by simp, by omega⟩
    | [4], _, _, _ => exact .inr ⟨_, rfl, hL, trivial, fun _ => by omega, by simp, by simp [Soft]⟩
    | 4 :: g :: G, hG, hE, _ =>
      have hs : g ≤ 2 := hG.2.1
      have hg := hG.2.2.1
      refine .inr ⟨.R L (o + 2) ((g + 1) :: G), by simp [next, show g ≤ 3 by omega], hL, ?_, fun _ => by omega, ?_, by omega⟩
      · refine ⟨by omega, ?_, hG.2.2.2.2⟩
        obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
        · trivial
        · trivial
      · intro e
        rcases hE e with h | h
        · exact .inl (by omega)
        · cases h
    | (g + 5) :: _, hG, _, _ => have := hG.1; omega
  | R L b G =>
    obtain ⟨hL, hG, hb, hE, h3⟩ := h
    right
    match L, hL, hb, hE with
    | [], _, _, hE =>
      by_cases h0 : b % 3 = 0
      · exact ⟨.C [] 4 (twos (b / 3) G), by simp [next, h0], trivial, gaps_twos _ hG, by omega, by simp, by omega⟩
      · refine ⟨.F [4] (twos (b / 3) G), by simp [next, h0], by simp, Nat.le_refl 4, gaps_twos _ hG, fun _ => ?_⟩
        rcases hE rfl with h | rfl
        · exact one_twos (by omega) _
        · match b / 3 with
          | 0 => exact id
          | k + 1 => exact id
    | 0 :: _, hL, _, _ => have := blocks_two hL; omega
    | (p + 1) :: L, hL, hb, _ =>
      have hb := hb (by simp)
      have hp := blocks_two hL
      have last : L = [] → 3 ≤ p := fun e => by have := blocks_last hL e; omega
      by_cases h0 : b % 3 = 0
      · exact ⟨.R L p (1 :: twos (b / 3) G), by simp [next, h0], blocks_tail hL, gaps_one h0 hb h3 hG, fun _ => by omega,
          fun e => .inl (last e), fun _ => show (1 : Nat) ≤ 2 by omega⟩
      · by_cases h1 : b % 3 = 1
        · exact ⟨.R L p (twos (b / 3 + 1) G), by simp [next, h1], blocks_tail hL, gaps_twos _ hG, fun _ => by omega,
            fun e => .inl (last e), fun _ => Nat.le_refl 2⟩
        · refine ⟨.F ((p + 1 + 4) :: L) (twos (b / 3) G), by simp [next, h0, h1], by simp,
            blocks_big (by omega) (blocks_tail hL), gaps_twos _ hG, fun e => ?_⟩
          simp at e

/-- **If the event never comes, the machine never halts.** -/
theorem not_halts_of_no_meet {t : Trip} (ht : t.Neat) (h : ∀ n t', nexts n t = some t' → ¬ t'.Meets) :
    ¬ TM.Halts trans t.cfg := by
  have key : ∀ n (t : Trip), t.Neat → (∀ n t', nexts n t = some t' → ¬ t'.Meets) → ∃ t', nexts n t = some t' := by
    intro n
    induction n with
    | zero => intro t _ _; exact ⟨t, rfl⟩
    | succ n ih =>
      intro t ht h
      rcases neat_next ht with hb | ⟨u, hu, gu⟩
      · exact absurd hb (h 0 t rfl)
      · obtain ⟨t', h'⟩ := ih u gu fun m t' hm => h (m + 1) t' (by simp [nexts, hu, hm])
        exact ⟨t', by simp [nexts, hu, h']⟩
  exact not_halts fun n => key n t ht h

theorem starts_neat : startA.Neat ∧ startB.Neat ∧ startC.Neat ∧ startE.Neat := by
  simp [startA, startB, startC, startE, Trip.Neat, Blocks, Gaps]

/-- **All four machines.**  If the event never comes from the four starting positions, the table never halts from blank
tape in any of the states A, B, C and E, so none of the four holdouts halts. -/
theorem four_of_no_meet
    (hA : ∀ n t, nexts n startA = some t → ¬ t.Meets) (hB : ∀ n t, nexts n startB = some t → ¬ t.Meets)
    (hC : ∀ n t, nexts n startC = some t → ¬ t.Meets) (hE : ∀ n t, nexts n startE = some t → ¬ t.Meets) :
    ¬ TM.Halts trans (TM.blankCfg .A) ∧ ¬ TM.Halts trans (TM.blankCfg .B) ∧
    ¬ TM.Halts trans (TM.blankCfg .C) ∧ ¬ TM.Halts trans (TM.blankCfg .E) :=
  have ⟨a, b, c, e⟩ := starts_neat
  ⟨not_halts_of_reaches from_A (not_halts_of_no_meet a hA), not_halts_of_reaches from_B (not_halts_of_no_meet b hB),
   not_halts_of_reaches from_C (not_halts_of_no_meet c hC), not_halts_of_reaches from_E (not_halts_of_no_meet e hE)⟩

end H156554

#print axioms H156554.four_of_no_meet
