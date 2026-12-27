import Atm
/-! The only way out of the rules is a crossed block of 4.

`Good` is a property of states of the arithmetic machine: every block behind the first has at least 3 cells, the
last one is a multiple of 3, and no run below the top of the stack is short (`okBelow`).  `good_next`: from a good
state the next move is defined and leads to a good state, unless the move is a sweep that crosses an inner block of
exactly 4 cells (`cross4`).  The state after 284 steps from blank tape is good (`good_start`).  So the Turing
machine halts only if some sweep of the arithmetic machine crosses an inner block of 4 (`halt_needs_cross4`), and before
that a split of a first block of exactly one cell, the only move that makes a block of 4 (`halt_needs_split1`). -/
namespace H77933
open TM

set_option linter.unusedSimpArgs false

/-- Runs under the separator `sp` are long enough: under a seam a run on a mark has 2 pairs and a run on a seam 1;
under a mark (or on top when the frame is off) one more each; the run at the left end has a pair under a mark. -/
def okBelow : Sep → List (Nat × Sep) → Prop
  | .bot, _ => True
  | _, [] => False
  | .seam, (_, .bot) :: _ => True
  | .seam, (n, .mark) :: S => 2 ≤ n ∧ okBelow .mark S
  | .seam, (n, .seam) :: S => 1 ≤ n ∧ okBelow .seam S
  | .mark, (n, .bot) :: _ => 1 ≤ n
  | .mark, (n, .mark) :: S => 3 ≤ n ∧ okBelow .mark S
  | .mark, (n, .seam) :: S => 2 ≤ n ∧ okBelow .seam S

/-- The blocks behind the first: at least one, each at least 3, the last a multiple of 3. -/
def Later : List Nat → Prop
  | [] => False
  | [d] => 3 ≤ d ∧ d % 3 = 0
  | d :: e :: B => 3 ≤ d ∧ Later (e :: B)

def Good : AState → Prop
  | ⟨(_, sp) :: S, true, b :: B⟩ => okBelow sp S ∧ 1 ≤ b ∧ Later B
  | ⟨[], false, b :: B⟩ => 1 ≤ b ∧ Later B
  | ⟨p :: S, false, b :: B⟩ => okBelow .mark (p :: S) ∧ 2 ≤ b ∧ Later B
  | _ => False

/-- A sweep over a stretch of `s` ones with the blocks `B` ahead crosses a block of 4. -/
def sw4 : Nat → List Nat → Bool
  | _, [] => false
  | s, c :: rest => s % 2 == 1 && (c == 4 || sw4 (c - 1) rest)

/-- The next move is a sweep that crosses an inner block of exactly 4 cells. -/
def cross4 (a : AState) : Bool :=
  match a.frame, a.blocks with
  | false, b :: B => sw4 b B
  | _, _ => false

theorem later_bump3 : ∀ B, (B = [] ∨ Later B) → Later (bump3 B) := by
  intro B h
  match B with
  | [] => simp [bump3, Later]
  | [d] => simp [bump3, Later] at h ⊢; omega
  | d :: e :: B => simp [bump3, Later] at h ⊢; exact h.2

theorem later_head (c : Nat) (B : List Nat) (h : Later (c :: B)) : 3 ≤ c ∧ (B = [] ∨ Later B) := by
  cases B with
  | nil => simp [Later] at h ⊢; omega
  | cons e B => simp only [Later] at h; exact ⟨h.1, Or.inr h.2⟩

theorem later_add3 (c : Nat) (B : List Nat) (h : Later (c :: B)) : Later ((c + 3) :: B) := by
  cases B with
  | nil => simp [Later] at h ⊢; omega
  | cons e B => simp only [Later] at h ⊢; exact ⟨by omega, h.2⟩

theorem later_cons (c : Nat) (B : List Nat) (hc : 3 ≤ c) (h : Later B) : Later (c :: B) := by
  cases B with
  | nil => simp [Later] at h
  | cons e B => simp only [Later]; exact ⟨hc, h⟩

/-- A last block of 3 behind a crossed prefix. -/
theorem shortEnd_good (X : List (Nat × Sep)) (h : okBelow .mark X) :
    ∃ a', shortEnd 2 .mark X = some a' ∧ Good a' := by
  match X, h with
  | [], h => simp [okBelow] at h
  | (0, sp) :: X, h => cases sp <;> simp [okBelow] at h
  | (1, .mark) :: X, h => simp [okBelow] at h
  | (1, .seam) :: X, h => simp [okBelow] at h
  | (1, .bot) :: X, _ => exact ⟨_, rfl, by simp [Good, Later]⟩
  | (2, .mark) :: X, h => simp [okBelow] at h
  | (2, .bot) :: X, _ => exact ⟨_, rfl, by simp [Good, Later]⟩
  | (2, .seam) :: [], h => simp [okBelow] at h
  | (2, .seam) :: (0, .bot) :: X, _ => exact ⟨_, rfl, by simp [Good, Later]⟩
  | (2, .seam) :: (0, .mark) :: X, h => simp [okBelow] at h
  | (2, .seam) :: (0, .seam) :: X, h => simp [okBelow] at h
  | (2, .seam) :: (n + 1, sp) :: X, h =>
    refine ⟨_, rfl, ?_⟩
    cases sp <;> simp [Good, Later, okBelow] at h ⊢ <;> first | exact h.2 | exact h
  | (3, sp) :: X, h => cases sp <;> refine ⟨_, rfl, ?_⟩ <;> simp [Good, Later, okBelow] at h ⊢ <;> exact h
  | (u + 4, sp) :: X, h =>
    refine ⟨_, rfl, ?_⟩
    cases sp <;> simp [Good, Later, okBelow] at h ⊢ <;> first | exact h.2 | exact h

/-- A sweep that crosses no block of 4 is defined and ends in a good state. -/
theorem sweep_good : ∀ (B : List Nat) (sp : Sep) (X : List (Nat × Sep)) (s : Nat),
    okBelow sp X → 1 ≤ s → (s % 2 = 1 → okBelow .mark ((1 + s / 2, sp) :: X)) →
    (Later B ∨ (B = [] ∧ sp = .mark ∧ s % 3 = 2)) → sw4 s B = false →
    ∃ a', sweepA 1 sp X s B = some a' ∧ Good a' := by
  intro B
  induction B with
  | nil =>
    intro sp X s hX hs hrun hB _
    rcases hB with hB | ⟨_, rfl, h3⟩
    · simp [Later] at hB
    · unfold sweepA
      by_cases ho : s % 2 = 1
      · have h2 : 2 ≤ 1 + s / 2 := by omega
        have h1 : 1 ≤ 1 + s / 2 := by omega
        simp only [ho, h1, h2, ↓reduceIte]
        exact ⟨_, rfl, by simp [Good, Later]; exact hX⟩
      · simp only [ho, ↓reduceIte]
        by_cases h4 : 4 ≤ 1 + s / 2
        · simp only [h4, ↓reduceIte]
          exact ⟨_, rfl, by simp [Good, Later]; exact hX⟩
        · simp only [h4, ↓reduceIte]
          have : 1 + s / 2 = 2 := by omega
          rw [this]
          exact shortEnd_good X hX
  | cons c rest ih =>
    intro sp X s hX hs hrun hB h4
    have hL : Later (c :: rest) := by
      rcases hB with hB | ⟨hB, _⟩
      · exact hB
      · cases hB
    obtain ⟨hc, hrest⟩ := later_head c rest hL
    unfold sweepA
    by_cases ho : s % 2 = 1
    · have hc2 : 2 ≤ c := by omega
      have hc1 : 1 ≤ c := by omega
      simp only [ho, hc1, hc2, ↓reduceIte]
      simp [sw4, ho] at h4
      refine ih .mark _ (c - 1) (hrun ho) (by omega) ?_ ?_ h4.2
      · intro hco
        simp only [okBelow]
        exact ⟨by omega, hrun ho⟩
      · rcases hrest with rfl | hr
        · right; simp [Later] at hL; exact ⟨rfl, rfl, by omega⟩
        · left; exact hr
    · have hc1 : 1 ≤ c := by omega
      have h2 : 2 ≤ 1 + s / 2 := by omega
      simp only [ho, hc1, h2, ↓reduceIte]
      exact ⟨_, rfl, by simp only [Good]; exact ⟨hX, hc1, later_bump3 _ hrest⟩⟩

theorem next_open (n : Nat) (sp : Sep) (S : List (Nat × Sep)) (b : Nat) (B : List Nat) :
    next ⟨(n + 1, sp) :: S, false, (b + 1) :: B⟩ = sweepA 1 .seam ((n, sp) :: S) (b + 1) B := by
  rcases n with _ | _ | n <;> cases sp <;> first | rfl | (rcases S with _ | ⟨⟨_ | _ | m, _ | _ | _⟩, S⟩ <;> first | rfl | (rcases S with _ | ⟨⟨_ | _ | _ | _ | _ | m', _ | _ | _⟩, S⟩ <;> rfl))

theorem next_open_nil (b : Nat) (B : List Nat) :
    next ⟨[], false, (b + 1) :: B⟩ = sweepA 1 .bot [] (b + 1) B := rfl

/-- **From a good state the next move is defined and leads to a good state, unless it is a sweep that crosses an
inner block of exactly 4 cells.** -/
theorem good_next (a : AState) (h : Good a) (h4 : cross4 a = false) : ∃ a', next a = some a' ∧ Good a' := by
  match a, h, h4 with
  | ⟨[], false, (b + 1) :: B⟩, h, h4 =>
    simp only [Good] at h
    rw [next_open_nil]
    exact sweep_good B .bot [] (b + 1) (by simp [okBelow]) (by omega) (by intro _; simp only [okBelow]; omega) (Or.inl h.2) h4
  | ⟨(0, sp) :: S, false, (b + 1) :: B⟩, h, _ => cases sp <;> simp [Good, okBelow] at h
  | ⟨(n + 1, sp) :: S, false, (b + 1) :: B⟩, h, h4 =>
    simp only [Good] at h
    rw [next_open]
    refine sweep_good B .seam _ (b + 1) ?_ (by omega) ?_ (Or.inl h.2.2) h4
    · cases sp <;> simp [okBelow] at h ⊢ <;> exact ⟨by omega, h.1.2⟩
    · intro ho
      cases sp <;> simp [okBelow] at h ⊢ <;> first | omega | exact ⟨by omega, by omega, h.1.2⟩
  | ⟨(r, sp) :: S, true, (b + 1) :: []⟩, h, _ => simp [Good, Later] at h
  | ⟨(r, sp) :: S, true, (b + 1) :: 0 :: B⟩, h, _ =>
    have := (later_head _ _ h.2.2).1; omega
  | ⟨(r + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨h.1, by omega, later_add3 _ _ h.2.2⟩⟩
  | ⟨(1, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨by omega, later_add3 _ _ h.2.2⟩⟩
  | ⟨(0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨by omega, later_add3 _ _ h.2.2⟩⟩
  | ⟨(1, .mark) :: [], true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(1, .mark) :: p :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨h.1, by omega, later_add3 _ _ h.2.2⟩⟩
  | ⟨(0, .mark) :: [], true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .mark) :: (0, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => cases sp <;> simp [Good, okBelow] at h
  | ⟨(0, .mark) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    refine ⟨_, rfl, ?_⟩
    simp only [Good] at h ⊢
    refine ⟨?_, by omega, later_add3 _ _ h.2.2⟩
    cases sp <;> simp [okBelow] at h ⊢ <;> first | exact h.1.2 | exact h.1
  | ⟨(1, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(1, .seam) :: (0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨by omega, later_add3 _ _ h.2.2⟩⟩
  | ⟨(1, .seam) :: (0, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(1, .seam) :: (0, .seam) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(1, .seam) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    refine ⟨_, rfl, ?_⟩
    simp only [Good] at h ⊢
    refine ⟨?_, by omega, later_add3 _ _ h.2.2⟩
    cases sp <;> simp [okBelow] at h ⊢ <;> first | exact h.1.2 | exact h.1
  | ⟨(0, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨by omega, later_add3 _ _ h.2.2⟩⟩
  | ⟨(0, .seam) :: (1, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨by omega, later_cons _ _ (by omega) h.2.2⟩⟩
  | ⟨(0, .seam) :: (0, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (1, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (0, .seam) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (1, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (1, .seam) :: (0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    exact ⟨_, rfl, by simp only [Good] at h ⊢; exact ⟨by omega, later_cons _ _ (by omega) h.2.2⟩⟩
  | ⟨(0, .seam) :: (1, .seam) :: (0, .mark) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (1, .seam) :: (0, .seam) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ => simp [Good, okBelow] at h
  | ⟨(0, .seam) :: (1, .seam) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    refine ⟨_, rfl, ?_⟩
    simp only [Good] at h ⊢
    refine ⟨?_, by omega, later_cons _ _ (by omega) h.2.2⟩
    cases sp <;> simp [okBelow] at h ⊢ <;> first | exact h.1.2 | exact h.1
  | ⟨(0, .seam) :: (n + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, h, _ =>
    refine ⟨_, rfl, ?_⟩
    simp only [Good] at h ⊢
    refine ⟨?_, by omega, later_cons _ _ (by omega) h.2.2⟩
    cases sp <;> simp [okBelow] at h ⊢ <;> exact h.1

theorem good_start : Good start := by simp [Good, start, Later]

theorem iterA_step : ∀ k (s a : AState), iterA k s = some a → iterA (k + 1) s = next a := by
  intro k
  induction k with
  | zero =>
    intro s a h; simp only [iterA, Option.some.injEq] at h; subst h
    simp only [iterA]; cases next s <;> rfl
  | succ k ih =>
    intro s a h
    rw [iterA] at h ⊢
    cases e : next s with
    | none => rw [e] at h; cases h
    | some s' => rw [e] at h; exact ih s' a h

/-- If no state of the run is about to cross a block of 4, every state of the run exists and is good. -/
theorem good_run (h : ∀ k a, iterA k start = some a → cross4 a = false) :
    ∀ k, ∃ a, iterA k start = some a ∧ Good a := by
  intro k
  induction k with
  | zero => exact ⟨start, rfl, good_start⟩
  | succ k ih =>
    obtain ⟨a, ha, hg⟩ := ih
    obtain ⟨a', hn, hg'⟩ := good_next a hg (h k a ha)
    exact ⟨a', by rw [iterA_step k _ _ ha, hn], hg'⟩

/-- **The criterion.**  If the Turing machine halts from blank tape, then the run of the arithmetic machine from the
third round start reaches a state whose next move is a sweep that crosses an inner block of exactly 4 cells. -/
theorem halt_needs_cross4 (h : HaltsFromBlank) : ∃ k a, iterA k start = some a ∧ cross4 a = true := by
  apply Classical.byContradiction
  intro hn
  apply no_halt_of_atm _ h
  intro k
  obtain ⟨a, ha, _⟩ := good_run (by
    intro k a ha
    cases e : cross4 a with
    | false => rfl
    | true => exact absurd ⟨k, a, ha, e⟩ hn) k
  exact ⟨a, ha⟩

/-! One step further back: where a block of 4 behind the first comes from. -/

/-- No block behind the first has exactly 4 cells. -/
def No4 (a : AState) : Prop := ∀ d ∈ a.blocks.tail, d ≠ 4

/-- The next move is a split of a first block of exactly one cell (an empty top run on a seam over a run with a
pair). -/
def split1 : AState → Bool
  | ⟨(0, .seam) :: (_ + 1, _) :: _, true, b :: _⟩ => b == 1
  | _ => false

theorem sw4_no4 : ∀ (B : List Nat) (s : Nat), (∀ d ∈ B, d ≠ 4) → sw4 s B = false := by
  intro B
  induction B with
  | nil => intro s _; rfl
  | cons c rest ih =>
    intro s h
    have h1 : c ≠ 4 := h c (by simp)
    have h2 := ih (c - 1) (fun d hd => h d (by simp [hd]))
    simp [sw4, h1, h2]

theorem cross4_no4 (a : AState) (h : No4 a) : cross4 a = false := by
  obtain ⟨S, f, B⟩ := a
  cases f with
  | true => rfl
  | false =>
    cases B with
    | nil => rfl
    | cons b B => exact sw4_no4 B b h

theorem later_ge3 : ∀ B, Later B → ∀ d ∈ B, 3 ≤ d := by
  intro B
  induction B with
  | nil => intro h; simp [Later] at h
  | cons c B ih =>
    intro h d hd
    obtain ⟨h1, h2⟩ := later_head c B h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · rcases h2 with rfl | h2
      · simp at hd
      · exact ih h2 d hd

theorem bump3_no4 (B : List Nat) (h3 : ∀ d ∈ B, 3 ≤ d) (h4 : ∀ d ∈ B, d ≠ 4) : ∀ d ∈ bump3 B, d ≠ 4 := by
  cases B with
  | nil => simp [bump3]
  | cons c B =>
    intro d hd
    simp only [bump3, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have := h3 c (by simp); omega
    · exact h4 d (by simp [hd])

theorem shortEnd_no4 (t : Nat) (sp : Sep) (X : List (Nat × Sep)) (a' : AState)
    (h : shortEnd t sp X = some a') : No4 a' := by
  unfold shortEnd at h
  split at h <;> first | (cases h; done) | (cases h; simp [No4])

theorem sweepA_no4 : ∀ (B : List Nat) (t : Nat) (sp : Sep) (X : List (Nat × Sep)) (s : Nat) (a' : AState),
    (∀ d ∈ B, 3 ≤ d) → (∀ d ∈ B, d ≠ 4) → sweepA t sp X s B = some a' → No4 a' := by
  intro B
  induction B with
  | nil =>
    intro t sp X s a' _ _ h
    unfold sweepA at h
    split at h
    · split at h <;> first | (cases h; done) | (cases h; simp [No4])
    · split at h
      · cases h; simp [No4]
      · exact shortEnd_no4 _ _ _ _ h
  | cons c rest ih =>
    intro t sp X s a' h3 h4 h
    have h3' : ∀ d ∈ rest, 3 ≤ d := fun d hd => h3 d (by simp [hd])
    have h4' : ∀ d ∈ rest, d ≠ 4 := fun d hd => h4 d (by simp [hd])
    unfold sweepA at h
    split at h
    · split at h
      · exact ih _ _ _ _ _ h3' h4' h
      · cases h
    · split at h
      · split at h
        · cases h; exact bump3_no4 _ h3' h4'
        · unfold shortLand at h
          split at h
          · cases h; exact bump3_no4 _ h3' h4'
          · cases h
      · cases h

/-- From a good state without a block of 4 behind the first, no move makes one except the split of a first block of 1. -/
theorem next_no4 (a a' : AState) (hg : Good a) (h4 : No4 a) (hs : split1 a = false) (h : next a = some a') : No4 a' := by
  have h3 : ∀ d ∈ a.blocks.tail, 3 ≤ d := by
    obtain ⟨S, f, B⟩ := a
    cases B with
    | nil => simp
    | cons b B =>
      have hL : Later B := by
        cases S with
        | nil => cases f with
          | true => simp [Good] at hg
          | false => simp only [Good] at hg; exact hg.2
        | cons p S => cases f <;> simp only [Good] at hg <;> exact hg.2.2
      exact later_ge3 B hL
  simp only [No4] at h4
  unfold next at h
  split at h
  all_goals first
    | (cases h; done)
    | exact sweepA_no4 _ _ _ _ _ _ h3 h4 h
    | (cases h
       simp only [No4, List.tail_cons, List.mem_cons, forall_eq_or_imp] at h3 h4 ⊢
       simp [split1] at hs
       first
         | exact ⟨by omega, h4.2⟩
         | exact ⟨by omega, h4.1, h4.2⟩
         | exact ⟨by omega, by omega, h4.1, h4.2⟩)
    | (cases h
       simp only [No4, List.tail_cons, List.mem_cons, forall_eq_or_imp] at h3 h4 ⊢
       first
         | exact ⟨by omega, h4.2⟩
         | exact ⟨by omega, h4.1, h4.2⟩)
    | (exfalso; simp [Good, okBelow] at hg)

/-- **The criterion, one step further back.**  If the Turing machine halts from blank tape, then the run of the
arithmetic machine from the third round start reaches a state whose next move splits a first block of exactly one
cell. -/
theorem halt_needs_split1 (h : HaltsFromBlank) : ∃ k a, iterA k start = some a ∧ split1 a = true := by
  apply Classical.byContradiction
  intro hn
  have hs : ∀ k a, iterA k start = some a → split1 a = false := by
    intro k a ha
    cases e : split1 a with
    | false => rfl
    | true => exact absurd ⟨k, a, ha, e⟩ hn
  apply no_halt_of_atm _ h
  have all : ∀ k, ∃ a, iterA k start = some a ∧ Good a ∧ No4 a := by
    intro k
    induction k with
    | zero => exact ⟨start, rfl, good_start, by simp [No4, start]⟩
    | succ k ih =>
      obtain ⟨a, ha, hg, h4⟩ := ih
      obtain ⟨a', hn, hg'⟩ := good_next a hg (cross4_no4 a h4)
      exact ⟨a', by rw [iterA_step k _ _ ha, hn], hg', next_no4 a a' hg h4 (hs k a ha) hn⟩
  intro k
  obtain ⟨a, ha, _⟩ := all k
  exact ⟨a, ha⟩

end H77933
