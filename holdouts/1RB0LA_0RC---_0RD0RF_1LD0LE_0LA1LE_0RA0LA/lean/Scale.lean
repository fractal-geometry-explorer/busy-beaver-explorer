import Atm
import Cross4
/-! What comes before a split of a small first block.

For every `N ≥ 1`: a split of a first block of at most `N` cells needs an earlier sweep that crosses a block of at
most `16 N + 5` cells (`split_needs_cross`), in the same round (`split_needs_cross_round`).  With `N = 1` and `halt_needs_split1`: a halt needs a crossed block of
at most 21 cells, before the split of a first block of one cell (`halt_needs_cross21`).

The proof is an invariant (`Big N`) that every move keeps unless it is such a sweep: the runs below the top of the
stack are long (`bigBelow`), and while the frame is on, the first block together with the top run is large enough
(`fr`) that the first block is at least `4 N + 2` when the frame goes off and at least `N + 1` when a run ends in a
split. -/
namespace H97059
open TM

set_option linter.unusedSimpArgs false

/-- The runs under the separator `sp` are long, for the size `N`. -/
def bigBelow (N : Nat) : Sep → List (Nat × Sep) → Prop
  | .bot, _ => True
  | _, [] => False
  | .seam, (_, .bot) :: _ => True
  | .seam, (n, .mark) :: S => 8 * N + 2 ≤ n ∧ bigBelow N .mark S
  | .seam, (n, .seam) :: S => 2 * N + 1 ≤ n ∧ bigBelow N .seam S
  | .mark, (_, .bot) :: _ => True
  | .mark, (n, .mark) :: S => 8 * N + 3 ≤ n ∧ bigBelow N .mark S
  | .mark, (n, .seam) :: S => 2 * N + 2 ≤ n ∧ bigBelow N .seam S

/-- The first block `b` in front of the top run `r` on `sp`. -/
def fr (N : Nat) : Sep → Nat → Nat → Prop
  | .bot, _, _ => True
  | .mark, r, b => r % 2 = 1 → 8 * N + 3 ≤ 2 * b + r
  | .seam, r, b => r % 2 = 0 → 2 * N + 2 ≤ 2 * b + r

def Big (N : Nat) : AState → Prop
  | ⟨(r, sp) :: S, true, b :: _⟩ => bigBelow N sp S ∧ fr N sp r b
  | ⟨[], false, _⟩ => True
  | ⟨p :: S, false, b :: _⟩ => bigBelow N .mark (p :: S) ∧ 4 * N + 2 ≤ b
  | _ => False

/-- A sweep over a stretch of `s` ones with the blocks `B` ahead crosses a block of at most `C` cells. -/
def swLe (C : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | s, c :: rest => s % 2 == 1 && (decide (c ≤ C) || swLe C (c - 1) rest)

/-- The next move is a sweep that crosses a block of at most `C` cells. -/
def crossLe (C : Nat) (a : AState) : Bool :=
  match a.frame, a.blocks with
  | false, b :: B => swLe C b B
  | _, _ => false

/-- The next move is a split of a first block of at most `N` cells. -/
def splitLe (N : Nat) : AState → Bool
  | ⟨(0, .seam) :: (_ + 1, .bot) :: _, true, b :: _⟩ => decide (b ≤ N)
  | ⟨(0, .seam) :: (_ + 1, .mark) :: _, true, b :: _⟩ => decide (b ≤ N)
  | ⟨(0, .seam) :: (_ + 1, .seam) :: _, true, b :: _⟩ => decide (b ≤ N)
  | _ => false

theorem sw4_swLe (C : Nat) (hC : 4 ≤ C) : ∀ (B : List Nat) (s : Nat), swLe C s B = false → sw4 s B = false := by
  intro B
  induction B with
  | nil => intro s _; rfl
  | cons c rest ih =>
    intro s h
    simp only [swLe, sw4, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, ih _ h2⟩

theorem cross4_crossLe (C : Nat) (hC : 4 ≤ C) (a : AState) (h : crossLe C a = false) : cross4 a = false := by
  obtain ⟨S, f, B⟩ := a
  cases f with
  | true => rfl
  | false =>
    cases B with
    | nil => rfl
    | cons b B => exact sw4_swLe C hC B b h

theorem splitLe_big (N : Nat) (a : AState) (h : Big N a) : splitLe N a = false := by
  unfold splitLe
  split <;> first | rfl | (simp only [Big, fr] at h; have h2 := h.2 (by simp); simp; omega)

/-- A sweep that crosses no block of at most `16 N + 5` cells ends in a big state. -/
theorem sweep_big (N : Nat) (hN : 1 ≤ N) : ∀ (B : List Nat) (sp : Sep) (X : List (Nat × Sep)) (s : Nat) (a' : AState),
    bigBelow N sp X → (s % 2 = 1 → bigBelow N .mark ((1 + s / 2, sp) :: X)) →
    (sp = .seam → 4 * N + 2 ≤ s) → (sp = .mark → 16 * N + 5 ≤ s) →
    (Later B ∨ (B = [] ∧ sp = .mark)) → swLe (16 * N + 5) s B = false →
    sweepA 1 sp X s B = some a' → Big N a' := by
  intro B
  induction B with
  | nil =>
    intro sp X s a' hX hrun _ hm hB _ h
    rcases hB with hB | ⟨_, rfl⟩
    · simp [Later] at hB
    · have hm := hm rfl
      unfold sweepA at h
      by_cases ho : s % 2 = 1
      · have h2 : 2 ≤ 1 + s / 2 := by omega
        have h1 : 1 ≤ 1 + s / 2 := by omega
        simp only [ho, h1, h2, ↓reduceIte] at h
        cases h
        exact ⟨hX, by simp only [fr]; omega⟩
      · have h4 : 4 ≤ 1 + s / 2 := by omega
        simp only [ho, h4, ↓reduceIte] at h
        cases h
        exact ⟨hX, by simp only [fr]; omega⟩
  | cons c rest ih =>
    intro sp X s a' hX hrun hs hm hB h4 h
    have hL : Later (c :: rest) := by
      rcases hB with hB | ⟨hB, _⟩
      · exact hB
      · cases hB
    obtain ⟨hc, hrest⟩ := later_head c rest hL
    unfold sweepA at h
    by_cases ho : s % 2 = 1
    · have hc2 : 2 ≤ c := by omega
      have hc1 : 1 ≤ c := by omega
      simp only [ho, hc1, hc2, ↓reduceIte] at h
      simp only [swLe, ho, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h4
      have h4 := h4.resolve_left (by simp)
      refine ih .mark _ (c - 1) a' (hrun ho) ?_ (by simp) (fun _ => by omega) ?_ h4.2 h
      · intro hco
        simp only [bigBelow]
        exact ⟨by omega, hrun ho⟩
      · rcases hrest with rfl | hr
        · right; exact ⟨rfl, rfl⟩
        · left; exact hr
    · have hc1 : 1 ≤ c := by omega
      simp only [ho, hc1, ↓reduceIte] at h
      cases sp with
      | bot =>
        split at h
        · cases h; exact ⟨hX, trivial⟩
        · unfold shortLand at h; split at h
          · simp_all
          · cases h
      | seam =>
        have := hs rfl
        have h2 : 2 ≤ 1 + s / 2 := by omega
        simp only [h2, ↓reduceIte] at h
        cases h; exact ⟨hX, by simp only [fr]; omega⟩
      | mark =>
        have := hm rfl
        have h2 : 2 ≤ 1 + s / 2 := by omega
        simp only [h2, ↓reduceIte] at h
        cases h; exact ⟨hX, by simp only [fr]; omega⟩

/-- Every move keeps `Big N`, unless it is a sweep that crosses a block of at most `16 N + 5` cells. -/
theorem big_next (N : Nat) (hN : 1 ≤ N) (a a' : AState) (hg : Good a) (h : Big N a)
    (h4 : crossLe (16 * N + 5) a = false) (hn : next a = some a') : Big N a' := by
  match a, hg, h, h4, hn with
  | ⟨[], false, (b + 1) :: B⟩, hg, h, h4, hn =>
    rw [next_open_nil] at hn
    simp only [Good] at hg
    exact sweep_big N hN B .bot [] (b + 1) a' (by simp [bigBelow]) (by intro _; simp [bigBelow]) (by simp) (by simp)
      (Or.inl hg.2) h4 hn
  | ⟨(0, sp) :: S, false, (b + 1) :: B⟩, hg, _, _, _ => cases sp <;> simp [Good, okBelow] at hg
  | ⟨(n + 1, sp) :: S, false, (b + 1) :: B⟩, hg, h, h4, hn =>
    rw [next_open] at hn
    simp only [Good] at hg
    simp only [Big] at h
    refine sweep_big N hN B .seam _ (b + 1) a' ?_ ?_ (fun _ => h.2) (by simp) (Or.inl hg.2.2) h4 hn
    · cases sp <;> simp only [bigBelow] at h ⊢ <;> exact ⟨by omega, h.1.2⟩
    · intro ho
      have hb := h.2
      cases sp <;> simp only [bigBelow] at h ⊢ <;> first | exact ⟨by omega, by omega, h.1.2⟩ | exact ⟨by omega, trivial⟩
  | ⟨(r, sp) :: S, true, (b + 1) :: []⟩, hg, _, _, _ => simp [Good, Later] at hg
  | ⟨(r, sp) :: S, true, (b + 1) :: 0 :: B⟩, hg, _, _, _ =>
    have := (later_head _ _ hg.2.2).1; omega
  | ⟨(r + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, hn =>
    cases hn; simp only [Big] at h ⊢
    refine ⟨h.1, ?_⟩
    cases sp <;> simp only [fr] at h ⊢ <;> omega
  | ⟨(1, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, _, hn => cases hn; trivial
  | ⟨(0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, _, hn => cases hn; trivial
  | ⟨(1, .mark) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(1, .mark) :: p :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, hn =>
    cases hn; simp only [Big, fr] at h ⊢; have h2 := h.2 (by simp); exact ⟨h.1, by omega⟩
  | ⟨(0, .mark) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(0, .mark) :: (0, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, hg, _, _, _ => cases sp <;> simp [Good, okBelow] at hg
  | ⟨(0, .mark) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, hn =>
    cases hn; cases sp <;> simp only [Big, bigBelow, fr] at h ⊢ <;> first | exact ⟨h.1.2, by omega⟩ | exact ⟨trivial, trivial⟩
  | ⟨(1, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(1, .seam) :: (0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, _, hn => cases hn; trivial
  | ⟨(1, .seam) :: (0, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(1, .seam) :: (0, .seam) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(1, .seam) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, hn =>
    cases hn; cases sp <;> simp only [Big, bigBelow, fr] at h ⊢ <;> first | exact ⟨h.1.2, by omega⟩ | exact ⟨trivial, trivial⟩
  | ⟨(0, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(0, .seam) :: (0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, _, hn => cases hn; trivial
  | ⟨(0, .seam) :: (1, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, _, hn => cases hn; trivial
  | ⟨(0, .seam) :: (0, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(0, .seam) :: (0, .seam) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ => simp [Big, bigBelow] at h
  | ⟨(0, .seam) :: (1, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ =>
    simp only [Big, bigBelow] at h; omega
  | ⟨(0, .seam) :: (1, .seam) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, _ =>
    simp only [Big, bigBelow] at h; omega
  | ⟨(0, .seam) :: (n + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, h, _, hn =>
    cases hn; cases sp <;> simp only [Big, bigBelow, fr] at h ⊢ <;> first | exact ⟨h.1.2, by omega⟩ | exact ⟨trivial, trivial⟩

/-- **A small split needs a small crossing before it.**  In a run from any good state with empty stack (a round start),
if the first block at a split at move `j` has at most `N` cells, then at an earlier move a sweep crosses a block of at
most `16 N + 5` cells. -/
theorem split_needs_cross_from (N : Nat) (hN : 1 ≤ N) (B : List Nat) (hB : Good ⟨[], false, B⟩) (j : Nat) (a : AState)
    (ha : iterA j ⟨[], false, B⟩ = some a) (hs : splitLe N a = true) :
    ∃ k b, k < j ∧ iterA k ⟨[], false, B⟩ = some b ∧ crossLe (16 * N + 5) b = true := by
  apply Classical.byContradiction
  intro hn
  have hc : ∀ k b, k < j → iterA k ⟨[], false, B⟩ = some b → crossLe (16 * N + 5) b = false := by
    intro k b hk hb
    cases e : crossLe (16 * N + 5) b with
    | false => rfl
    | true => exact absurd ⟨k, b, hk, hb, e⟩ hn
  have all : ∀ k, k ≤ j → ∃ b, iterA k ⟨[], false, B⟩ = some b ∧ Good b ∧ Big N b := by
    intro k
    induction k with
    | zero => intro _; exact ⟨_, rfl, hB, by simp [Big]⟩
    | succ k ih =>
      intro hk
      obtain ⟨b, hb, hg, hB⟩ := ih (by omega)
      have h4 := hc k b (by omega) hb
      obtain ⟨b', hnx, hg'⟩ := good_next b hg (cross4_crossLe _ (by omega) b h4)
      exact ⟨b', by rw [iterA_step k _ _ hb, hnx], hg', big_next N hN b b' hg hB h4 hnx⟩
  obtain ⟨b, hb, _, hB⟩ := all j (Nat.le_refl j)
  rw [ha] at hb; cases hb
  rw [splitLe_big N a hB] at hs; cases hs

theorem iterA_from : ∀ (j k : Nat) (a b : AState), iterA j a = some b → iterA (j + k) a = iterA k b := by
  intro j
  induction j with
  | zero => intro k a b h; simp only [iterA, Option.some.injEq] at h; subst h; simp
  | succ j ih =>
    intro k a b h
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [iterA] at h ⊢
    cases e : next a with
    | none => rw [e] at h; cases h
    | some a' => rw [e] at h; exact ih k a' b h

/-- **The crossing is in the same round as the split.**  If the run from blank tape is at a good round start at move
`i` and splits a first block of at most `N` cells at move `j ≥ i`, a sweep crosses a block of at most `16 N + 5`
cells at a move from `i` on and before `j`. -/
theorem split_needs_cross_round (N : Nat) (hN : 1 ≤ N) (i j : Nat) (hij : i ≤ j) (B : List Nat) (a : AState)
    (hi : iterA i start = some ⟨[], false, B⟩) (hB : Good ⟨[], false, B⟩) (ha : iterA j start = some a)
    (hs : splitLe N a = true) :
    ∃ k b, i ≤ k ∧ k < j ∧ iterA k start = some b ∧ crossLe (16 * N + 5) b = true := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [iterA_from i d _ _ hi] at ha
  obtain ⟨k, b, hk, hb, hc⟩ := split_needs_cross_from N hN B hB d a ha hs
  exact ⟨i + k, b, by omega, by omega, by rw [iterA_from i k _ _ hi]; exact hb, hc⟩

theorem split_needs_cross (N : Nat) (hN : 1 ≤ N) (j : Nat) (a : AState) (ha : iterA j start = some a)
    (hs : splitLe N a = true) : ∃ k b, k < j ∧ iterA k start = some b ∧ crossLe (16 * N + 5) b = true :=
  split_needs_cross_from N hN [12, 6] good_start j a ha hs

theorem split1_splitLe (a : AState) (h : split1 a = true) : splitLe 1 a = true := by
  unfold split1 at h
  split at h
  · rename_i n sp S b B
    have : b = 1 := by simpa using h
    subst this; cases sp <;> rfl
  · cases h

/-- **What a halt needs, in order.**  If the Turing machine halts from blank tape, the run of the arithmetic machine
splits a first block of exactly one cell at some move `j`; and from every round start `i` up to `j` at which the state
is good there is a move before `j` that crosses a block of at most 21 cells.  With `i = 0` there is at least one. -/
theorem halt_needs_cross21 (h : HaltsFromBlank) : ∃ j a, iterA j start = some a ∧ split1 a = true ∧
    ∀ i B, i ≤ j → iterA i start = some ⟨[], false, B⟩ → Good ⟨[], false, B⟩ →
      ∃ k b, i ≤ k ∧ k < j ∧ iterA k start = some b ∧ crossLe 21 b = true := by
  obtain ⟨j, a, ha, hs⟩ := halt_needs_split1 h
  exact ⟨j, a, ha, hs, fun i B hij hi hB =>
    split_needs_cross_round 1 (by omega) i j hij B a hi hB ha (split1_splitLe a hs)⟩

end H97059
