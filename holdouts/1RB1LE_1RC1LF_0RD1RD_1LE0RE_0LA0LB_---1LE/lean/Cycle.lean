import EightLaw

/-!
# The cycle as a map on lists of runs (7 December 2026)

`RoundLaw.lean` and `OverflowLaw.lean` together: from a left-end visit, the next left-end visit is given by `stepL`
on the list of runs, as long as the visit has an odd run (a round) or only runs 2 and 4 (an overflow).  Since
8 December (`SixLaw.lean`) an overflow may also have runs of 6, and since 14 December (`EightLaw.lean`) runs of 8
to 14.  `stepL` gives `none` for an overflow with an even run of 16 or more (the case left open) and for an overflow
with a run 12 or 14 whose sweep finds no odd run (where the machine halts).  `never_halts_of_iter`: if the list map
never gives `none`, the machine never halts.  From blank tape the first left-end visit is `[1, 2, 1]`
(step 20), so the machine (and, by `Twin.lean`, its twin, whose start in state B gives `[1, 1]` at step 5) never
halts if the list map from that list never gives `none`.
-/

namespace H99198

open TM

/-- One left-end visit to the next, on the list of runs: a round, an overflow from runs 2 to 14, or `none` (an
overflow with a run of 16 or more, or one with a run 12 or 14 where the machine halts). -/
def stepL (x : List Nat) : Option (List Nat) :=
  match scanF x with
  | some y => some (2 :: y)
  | none =>
    if x.all (fun r => r == 2 || r == 4 || r == 6 || r == 8 || r == 10 || r == 12 || r == 14) then ovfF8 x else none

/-- `n` steps of the list map. -/
def iterL : Nat → List Nat → Option (List Nat)
  | 0, x => some x
  | n + 1, x => (iterL n x).bind stepL

/-- One step of the list map is at least one step of the machine, from one left-end visit to the next. -/
theorem stepL_sound (x y : List Nat) (hx : Pos x) (h : stepL x = some y) :
    Pos y ∧ ∃ n, steps (n + 1) (lv x) = some (lv y) := by
  unfold stepL at h
  cases hs : scanF x with
  | some y' =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, round_law x y' hx hs⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · decide
    · exact pos_scanF x y' hx hs a ha
  | none =>
    rw [hs] at h
    by_cases ha : x.all (fun r => r == 2 || r == 4 || r == 6 || r == 8 || r == 10 || r == 12 || r == 14) = true
    · simp only [ha, ite_true] at h
      have h2t : ∀ r ∈ x, Ev14 r := by
        intro r hr
        have := List.all_eq_true.mp ha r hr
        simpa [Ev14, or_assoc] using this
      exact overflow_law_runs8 x y h2t h
    · simp [ha] at h

/-- If the list map from `x` is defined at every step, the machine runs forever from the left-end visit `lv x`. -/
theorem lv_forever (x : List Nat) (hx : Pos x) (h : ∀ n, iterL n x ≠ none) :
    ∀ n, ∃ c', steps n (lv x) = some c' := by
  have key : ∀ n, ∃ y m, iterL n x = some y ∧ Pos y ∧ n ≤ m ∧ steps m (lv x) = some (lv y) := by
    intro n
    induction n with
    | zero => exact ⟨x, 0, rfl, hx, Nat.le_refl 0, rfl⟩
    | succ n ih =>
      obtain ⟨y, m, hy, hpy, hnm, hm⟩ := ih
      have hne := h (n + 1)
      simp only [iterL, hy, Option.bind_some] at hne
      cases hs : stepL y with
      | none => exact absurd hs hne
      | some z =>
        obtain ⟨hpz, k, hk⟩ := stepL_sound y z hpy hs
        refine ⟨z, m + (k + 1), ?_, hpz, by omega, steps_seq trans hm hk⟩
        simp only [iterL, hy, Option.bind_some, hs]
  apply forall_of_unbounded trans (fun m => ∃ y, steps m (lv x) = some (lv y))
  · intro n
    obtain ⟨y, m, _, _, hnm, hm⟩ := key n
    exact ⟨m, hnm, y, hm⟩
  · intro m ⟨y, hy⟩
    exact ⟨_, hy⟩

/-- **The reduction.** If the list map from `x` is defined at every step, the machine never halts from the
left-end visit `lv x`. -/
theorem never_halts_of_iter (x : List Nat) (hx : Pos x) (h : ∀ n, iterL n x ≠ none) : ¬ Halts trans (lv x) :=
  not_halts_of_forall trans (lv_forever x hx h)

/-- From blank tape the machine reaches the left-end visit `[1, 2, 1]` at step 20. -/
theorem blank_lv : steps 20 init = some (lv [1, 2, 1]) := by
  have e : lv [1, 2, 1] = (⟨blank, cons false (cons true (cons false (cons true (cons true (cons false
      (cons true blank)))))), .E⟩ : Config) := by
    show (⟨blank, cons false (cons true (cons false (cons true (cons true (cons false (cons true
      (cons false blank))))))), .E⟩ : Config) = _
    rw [cons_false_blank]
  rw [e]; rfl

/-- Started in state B on blank tape, it reaches the left-end visit `[1, 1]` at step 5 (for the twin). -/
theorem blankB_lv : steps 5 (TM.blankCfg .B : Config) = some (lv [1, 1]) := by
  have e : lv [1, 1] = (⟨blank, cons false (cons true (cons false (cons true blank))), .E⟩ : Config) := by
    show (⟨blank, cons false (cons true (cons false (cons true (cons false blank)))), .E⟩ : Config) = _
    rw [cons_false_blank]
  rw [e]; rfl

theorem never_halts_from (c : Config) (k : Nat) (x : List Nat) (hk : steps k c = some (lv x)) (hx : Pos x)
    (h : ∀ n, iterL n x ≠ none) : ¬ Halts trans c := by
  apply not_halts_of_forall
  apply forall_of_unbounded trans (fun m => k ≤ m)
  · intro n; exact ⟨n + k, by omega, by omega⟩
  · intro m hm
    obtain ⟨c', hc'⟩ := lv_forever x hx h (m - k)
    exact ⟨c', by rw [show m = k + (m - k) by omega]; exact steps_seq trans hk hc'⟩

/-- **Never halts from blank tape** if the list map from `[1, 2, 1]` is defined at every step, that is, never
reaches an overflow with a run of 16 or more or a halting run 12 or 14. -/
theorem never_halts_of_listmap (h : ∀ n, iterL n [1, 2, 1] ≠ none) : ¬ HaltsFromBlank :=
  never_halts_from init 20 [1, 2, 1] blank_lv (pos_lit _ (by decide)) h

/-- The same for the machine started in state B, which by `Twin.lean` halts exactly when the twin
1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD halts from blank tape. -/
theorem never_halts_B_of_listmap (h : ∀ n, iterL n [1, 1] ≠ none) : ¬ Halts trans (TM.blankCfg .B : Config) :=
  never_halts_from _ 5 [1, 1] blankB_lv (pos_lit _ (by decide)) h

end H99198
