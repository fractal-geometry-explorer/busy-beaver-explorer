import Pure

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: the counter's epoch as a computation

`evEpoch w` runs the counter's epoch on a concrete word `w` (then blank tape) with the evaluator `ev` of
`Epoch.lean`: 2047 visits, one visit of `110 . x`, which must leave `1100 . z`, then 253952 visits of `z`.
`evEpoch_sound`: if it returns `w'`, then `Epoch (w . blank) (w' . blank)`. So the counter lemma becomes a
statement about one terminating function, for every word of the invariant's shape (`CounterLemmaEv`).
-/

namespace H130321

open TM

namespace VisitN

/-- `n` visits in a row are a chain of single visits. -/
theorem to_chain : ∀ {n : Nat} {S S' : Tape}, VisitN n S S' →
    ∃ T : Nat → Tape, T 0 = S ∧ T n = S' ∧ ∀ k, k < n → Visit (T k) (T (k + 1))
  | 0, S, _, h => by
    rw [eq_of_zero h]
    exact ⟨fun _ => S, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, S, S', h => by
    cases h with
    | succ hv hr =>
      rename_i S1
      obtain ⟨T, h0, hn, hs⟩ := to_chain hr
      refine ⟨fun k => if k = 0 then S else T (k - 1), by simp, by simpa using hn, ?_⟩
      intro k hk
      by_cases k0 : k = 0
      · subst k0; simpa [h0] using hv
      · have := hs (k - 1) (by omega)
        simp only [k0, ite_false, show ¬ (k + 1 = 0) by omega]
        rw [show k + 1 - 1 = k - 1 + 1 by omega]
        exact this

end VisitN

/-- An epoch from its three parts. -/
theorem epoch_of_parts {B X Z B' : Tape} (h1 : VisitN 2047 B X)
    (h2 : Visit (app [true, true, false] X) (app [true, true, false, false] Z)) (h3 : VisitN 253952 Z B') :
    Epoch B B' := by
  obtain ⟨T1, a0, an, as⟩ := VisitN.to_chain h1
  obtain ⟨T3, b0, bn, bs⟩ := VisitN.to_chain h3
  refine ⟨fun k => if k ≤ 2047 then T1 k else T3 (k - 2048), ⟨?_, ?_, ?_⟩, by simp [a0], by simp [bn]⟩
  · intro k hk
    have := as k hk
    simp only [show k ≤ 2047 by omega, show k + 1 ≤ 2047 by omega, ite_true]
    exact this
  · intro _
    simp only [Nat.le_refl, ite_true, show ¬ (2047 + 1 ≤ 2047) by omega, ite_false, an]
    rw [show 2047 + 1 - 2048 = 0 by rfl, b0]
    exact h2
  · intro k hk1 hk2
    simp only [show ¬ (k ≤ 2047) by omega, show ¬ (k + 1 ≤ 2047) by omega, ite_false]
    rw [show k + 1 - 2048 = k - 2048 + 1 by omega]
    exact bs (k - 2048) (by omega)

/-- Blank room behind the word. -/
def pad : List Bool := List.replicate 256 false

def evFuel : Nat := 100000

/-- The counter's epoch, computed. -/
def evEpoch (w : List Bool) : Option (List Bool) :=
  match ev 0 0 evFuel 2047 (w ++ pad) 1 with
  | some (x, _) =>
    match ev 0 0 evFuel 1 (true :: true :: false :: x ++ pad) 1 with
    | some (true :: true :: false :: false :: z, _) =>
      match ev 0 0 evFuel 253952 (z ++ pad) 1 with
      | some (b, _) => some (trimZ b)
      | none => none
    | _ => none
  | none => none

theorem app_pad (w : List Bool) : app (w ++ pad) blank = app w blank := by
  rw [← app_app, app_zeros_blank _ (List.all_eq_true.mpr (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl))]

theorem evEpoch_sound {w w' : List Bool} (h : evEpoch w = some w') : Epoch (app w blank) (app w' blank) := by
  unfold evEpoch at h
  split at h
  · rename_i x k1 e1
    split at h
    · rename_i z k2 e2
      split at h
      · rename_i b k3 e3
        cases h
        have s1 := ev_sound chain_blank _ _ _ _ _ _ e1
        have s2 := ev_sound chain_blank _ _ _ _ _ _ e2
        have s3 := ev_sound chain_blank _ _ _ _ _ _ e3
        simp only [app_pad] at s1 s3
        rw [app_trimZ]
        refine epoch_of_parts s1 ?_ s3
        have := VisitN.of_one s2
        simp only [List.cons_append, app_cons, app_pad] at this
        exact this
      · cases h
    · cases h
  · cases h

/-- The counter lemma as a statement about `evEpoch`: for every word with the shape of `InvStar`, the computed
epoch succeeds and its result has the shape again. Implies `CounterLemma`. -/
def CounterLemmaEv : Prop :=
  ∀ f I, fracOK 0 (Pre ++ f) = true → sOK SBound (Pre ++ f) = true → (I = I1 ∨ I = I0) →
    ∃ f' I', fracOK 0 (Pre ++ f') = true ∧ sOK SBound (Pre ++ f') = true ∧ (I' = I1 ∨ I' = I0) ∧
      ∃ w', evEpoch (enc (Pre ++ f ++ I)) = some w' ∧ app w' blank = app (enc (Pre ++ f' ++ I')) blank

theorem counterLemma_of_ev (h : CounterLemmaEv) : CounterLemma := by
  rintro B ⟨f, hf, hs, hB⟩
  have hI : ∃ I, (I = I1 ∨ I = I0) ∧ B = app (enc (Pre ++ f ++ I)) blank := by
    rcases hB with hB | hB
    · exact ⟨I1, Or.inl rfl, hB⟩
    · exact ⟨I0, Or.inr rfl, hB⟩
  obtain ⟨I, hI, rfl⟩ := hI
  obtain ⟨f', I', hf', hs', hI', w', he, hw'⟩ := h f I hf hs hI
  refine ⟨_, evEpoch_sound he, f', hf', hs', ?_⟩
  rw [hw']
  rcases hI' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The counter at top visit 52 (epoch 13). -/
def B13 : List Bool := [false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true]

/-- A check of the decomposition on the real run: the computed epoch takes the counter of epoch 12 to that of
epoch 13. -/
theorem evEpoch_B12 : evEpoch B12 = some B13 := by decide +kernel

end H130321
