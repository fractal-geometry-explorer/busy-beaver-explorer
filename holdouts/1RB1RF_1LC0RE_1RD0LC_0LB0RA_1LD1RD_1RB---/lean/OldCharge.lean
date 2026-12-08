import Frame

/-! # A charged block with a large enough budget never runs out

`reach B S`: the right part `S`, followed on its own orbit (`sstep`, one step per arrival of the borrow), never
halts and becomes a free tail (`freeS`) after at most `B` arrivals.  If the block in front of `S` holds more than
`B`, it cannot run out while `S` is still there: it loses at most one per arrival and nothing otherwise
(`frame`).  So the pair formed by that block and the first group of `S` never causes a halt
(`old_charge_harmless`). -/

namespace H40361

/-- `S` is a free tail: behind a block, the groups `S` are those the end-of-round events leave, and the pair
of the block with them is not constrained (`tailFree` of `Charge.lean`). -/
def freeS (S : List (Nat × Nat)) : Bool := tailFree ((0, 1) :: S)

/-- At most `B` arrivals take `S`, on its own orbit and without a halt, to a free tail. -/
inductive reach : Nat → List (Nat × Nat) → Prop
  | free {B : Nat} {S : List (Nat × Nat)} : freeS S = true → reach B S
  | step {B : Nat} {S S' : List (Nat × Nat)} : sstep S = some S' → reach B S' → reach (B + 1) S

theorem reach_mono {B B' : Nat} {S : List (Nat × Nat)} (h : reach B S) (hB : B ≤ B') : reach B' S := by
  induction h generalizing B' with
  | free hf => exact .free hf
  | step hs _ ih =>
    obtain ⟨c, rfl⟩ : ∃ c, B' = c + 1 := ⟨B' - 1, by omega⟩
    exact .step hs (ih (by omega))

theorem reach_inv {B : Nat} {S : List (Nat × Nat)} (h : reach B S) (hf : freeS S = false) :
    ∃ B' S', B = B' + 1 ∧ sstep S = some S' ∧ reach B' S' := by
  cases h with
  | free h' => rw [h'] at hf; cases hf
  | step hs h' => exact ⟨_, _, rfl, hs, h'⟩

/-- **The charged block never runs out.**  Start from `L ++ (d, x) :: S` with `reach B S` and `B < x`.  If the
model halts after `k` bounces, then at some earlier bounce `j` the list was still `L' ++ (d', x') :: S'` with a
budget `B' < x'` (so `x' ≥ 1`), and that bounce was one of:

* a halt that `L' ++ [(d', x')]` makes on its own: the block is not empty, so the halt is caused by groups left
  of the right part, not by the pair of the block and the first group of `S'`;
* a state where `S'` is a free tail: the pair is gone, the block is the last group;
* a bounce that merges the block into the front block: the pair is gone. -/
theorem old_charge_harmless : ∀ (k n0 : Nat) (L : List (Nat × Nat)) (d x : Nat) (S : List (Nat × Nat)) (B : Nat),
    reach B S → B < x → runM k (.next n0 (L ++ (d, x) :: S)) = .halt →
    ∃ j < k, ∃ n0' L' d' x' S' B', runM j (.next n0 (L ++ (d, x) :: S)) = .next n0' (L' ++ (d', x') :: S') ∧
      reach B' S' ∧ B' < x' ∧
      (bounceM n0' (L' ++ [(d', x')]) = .halt ∨ freeS S' = true ∨ intoFront n0' (L' ++ [(d', x')])) := by
  intro k
  induction k with
  | zero => intro n0 L d x S B _ _ h; cases h
  | succ k ih =>
    intro n0 L d x S B hr hB h
    have here : ∀ P : Prop, P → (P → bounceM n0 (L ++ [(d, x)]) = .halt ∨ freeS S = true ∨
        intoFront n0 (L ++ [(d, x)])) →
        ∃ j < k + 1, ∃ n0' L' d' x' S' B', runM j (.next n0 (L ++ (d, x) :: S)) =
          .next n0' (L' ++ (d', x') :: S') ∧ reach B' S' ∧ B' < x' ∧
          (bounceM n0' (L' ++ [(d', x')]) = .halt ∨ freeS S' = true ∨ intoFront n0' (L' ++ [(d', x')])) :=
      fun P hp f => ⟨0, by omega, n0, L, d, x, S, B, rfl, hr, hB, f hp⟩
    cases hf : freeS S with
    | true => exact here _ hf (fun h => Or.inr (Or.inl h))
    | false =>
      obtain ⟨B1, S1, rfl, hs1, hr1⟩ := reach_inv hr hf
      have hx : x ≠ 0 := by omega
      obtain ⟨fh, fn⟩ := frame n0 L d x hx S
      simp only [runM] at h
      cases hb : bounceM n0 (L ++ (d, x) :: S) with
      | halt =>
        rcases fh hb with h' | h'
        · exact here _ h' (fun h => Or.inl h)
        · rw [hs1] at h'; cases h'
      | stuck => exact absurd hb (bounceM_ne_stuck _ _)
      | next n1 G1 =>
        rw [hb] at h
        rcases fn n1 G1 hb with ⟨L', d', x', rfl, hxx⟩ | ⟨L', d', x', S', hs, rfl, hxx⟩ | hi
        · obtain ⟨j, hj, rest⟩ := ih n1 L' d' x' S (B1 + 1) hr (by omega) h
          refine ⟨j + 1, by omega, ?_⟩
          simp only [runM, hb]
          exact rest
        · rw [hs1] at hs
          cases hs
          obtain ⟨j, hj, rest⟩ := ih n1 L' d' x' S1 B1 hr1 (by omega) h
          refine ⟨j + 1, by omega, ?_⟩
          simp only [runM, hb]
          exact rest
        · exact here _ hi (fun h => Or.inr (Or.inr h))

end H40361
