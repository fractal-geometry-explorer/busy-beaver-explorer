import OpenPlace

/-!
# A row of tokens on which one wall halts the machine

* `stops`: run a word with an unknown rest until the machine halts; `stops_sound`.
* **`halting_row`**: one wall in front of 24 tokens, all of them at most 3.  At the 16th visit the machine halts, whatever stands to the left and
  whatever follows on the right.

So "one wall in front of small tokens" does not keep the machine from halting: a proof that it never halts has to say which rows come up.
The row was made shorter from one that was found by `py/one_wall.py`; there are several bad meetings, one of them right in front of what
an earlier one has left.
-/

namespace H124153

open TM

/-- Run as `go` does, until the machine halts. -/
def stops : Nat → List Bool → List Bool → St → Bool → Nat → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, l, r, q, b, i =>
    match edge q l r b with
    | some [] => false
    | some (a :: l) => stops n l [a] .A true (i + 1)
    | none =>
      match r with
      | [] => false
      | a :: r =>
        match trans q a with
        | none => true
        | some (w, .R, q) => stops n (w :: l) r q b i
        | some (w, .L, q) =>
          match l with
          | c :: l => stops n l (c :: w :: r) q b i
          | [] => false

theorem stops_sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) (n : Nat) : ∀ (l r : List Bool) (q : St) (b : Bool) (i : Nat),
    stops n l r q b i = true → ∀ Y, Rest X b i Y → ∀ L, Halts trans ⟨app l L, app r Y, q⟩ := by
  induction n with
  | zero => intro l r q b i h; cases h
  | succ n ih =>
    intro l r q b i h Y hY L
    have one : ∀ {c c' : Config}, step c = some c' → steps 1 c = some c' := by
      intro c c' h; exact TM.steps_succ_of_step trans 0 h
    unfold stops at h
    split at h
    · cases h
    · obtain ⟨m, Q, hQ, h1⟩ := edge_sound hX (by assumption) hY
      exact (halts_iff_of_steps' trans (h1 L)).mpr (ih _ _ _ _ _ h Q hQ L)
    · split at h
      · cases h
      · split at h
        · rename_i ht
          exact ⟨0, _, rfl, by simp only [TM.step, app_cons, cons_zero, ht]⟩
        · rename_i ht
          refine (halts_iff_of_steps' trans (one ?_)).mpr (ih _ _ _ _ _ h Y hY L)
          simp only [TM.step, app_cons, cons_zero, ht]
          rfl
        · rename_i ht
          split at h
          · refine (halts_iff_of_steps' trans (one ?_)).mpr (ih _ _ _ _ _ h Y hY L)
            simp only [TM.step, app_cons, cons_zero, ht]
            rfl
          · cases h

/-- The tokens in front of the wall. -/
def haltingRow : List Nat := [0, 0, 0, 0, 0, 3, 3, 3, 1, 0, 0, 0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 1, 1, 1]

/-- `k` visits, and in the next one the machine halts. -/
def stopsAfter (fuel k : Nat) (S : List Bool) : Bool :=
  match rounds fuel k S 0 with
  | some (S, i) => stops fuel [true, true, false] S .A false i
  | none => false

theorem stopsAfter_sound {fuel k : Nat} {S : List Bool} (h : stopsAfter fuel k S = true) {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) :
    ∃ R, Nexts k (app S (X 0)) R ∧ ∀ L, Halts trans ⟨app [true, true, false] L, R, .A⟩ := by
  unfold stopsAfter at h
  split at h
  · rename_i S' i e
    exact ⟨_, rounds_sound hX _ _ _ _ _ _ e, stops_sound hX _ _ _ _ _ _ h _ rfl⟩
  · cases h

/-- **One wall and 24 small tokens**: after 15 visits, the next one halts the machine, whatever is on the left and behind the tokens. -/
theorem halting_row {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) :
    ∃ R, Nexts 15 (app wall (app (tT haltingRow) (X 0))) R ∧ ∀ L, Halts trans ⟨app [true, true, false] L, R, .A⟩ := by
  rw [app_app]
  exact stopsAfter_sound (fuel := 5000) (by decide +kernel) hX

#print axioms halting_row

end H124153
