import EightLaw

/-!
# The cycle as a map on lists of runs (7 December 2026)

`RoundLaw.lean` and `OverflowLaw.lean` together: from a left-end visit, the next left-end visit is given by `stepL`
on the list of runs, as long as the visit has an odd run (a round) or only runs 2 and 4 (an overflow).  Since
8 December (`SixLaw.lean`) an overflow may also have runs of 6, and since 14 December (`EightLaw.lean`) runs of 8
and 10.  The one case left open is an overflow with an even run of 12 or more, where `stepL` gives `none`.  `never_halts_of_iter`: if the
list map never reaches that case, the machine never halts.  From blank tape the first left-end visit is `[1, 2, 1]`
(step 20), so the machine (and, by `Twin.lean`, its twin, whose start in state B gives `[1, 1]` at step 5) never
halts if the list map from that list never reaches an overflow with a run of 12 or more.
-/

namespace H99198

open TM

/-- One left-end visit to the next, on the list of runs: a round, an overflow from runs 2 to 10, or `none`. -/
def stepL (x : List Nat) : Option (List Nat) :=
  match scanF x with
  | some y => some (2 :: y)
  | none => if x.all (fun r => r == 2 || r == 4 || r == 6 || r == 8 || r == 10) then some (ovfF8 x) else none

/-- `n` steps of the list map. -/
def iterL : Nat → List Nat → Option (List Nat)
  | 0, x => some x
  | n + 1, x => (iterL n x).bind stepL

def Pos (x : List Nat) : Prop := ∀ r ∈ x, 0 < r

theorem pos_tailF (r : List Nat) (h : Pos r) : Pos (tailF r) := by
  cases r with
  | nil => intro a ha; simp [tailF] at ha; omega
  | cons s rest =>
    intro a ha
    simp only [tailF, List.mem_cons] at ha
    rcases ha with rfl | ha
    · omega
    · exact h a (by simp [ha])

theorem pos_append (a b : List Nat) (ha : Pos a) (hb : Pos b) : Pos (a ++ b) := by
  intro r hr; rcases List.mem_append.mp hr with h | h; exact ha r h; exact hb r h

theorem pos_rep (n c : Nat) (hc : 0 < c) : Pos (List.replicate n c) := by
  intro r hr; rw [List.eq_of_mem_replicate hr]; exact hc

theorem pos_lit (l : List Nat) (h : ∀ r ∈ l, 0 < r) : Pos l := h

theorem pos_scanF : ∀ (x y : List Nat), Pos x → scanF x = some y → Pos y := by
  intro x
  induction x with
  | nil => intro y _ h; simp [scanF] at h
  | cons r rest ih =>
    intro y hx hy
    have hrest : Pos rest := fun r' h' => hx r' (by simp [h'])
    by_cases he : r % 2 = 0
    · simp only [scanF, he, ite_true, Option.map_eq_some_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact pos_append _ _ (pos_rep _ _ (by decide))
        (fun a ha => by
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · decide
          · exact ih y' hrest hy' a ha)
    · simp only [scanF, he, ite_false, Option.some.injEq] at hy
      subst hy
      exact pos_append _ _ (pos_rep _ _ (by decide)) (pos_tailF _ hrest)

theorem pos_midOutL (w : Nat) (r : List Nat) (h : Pos r) : Pos (midOutL w r) :=
  pos_append _ _ (pos_append _ _ (pos_rep _ _ (by decide)) (pos_lit _ (by decide))) (pos_tailF _ h)

theorem pos_firstOutL (w : Nat) (r : List Nat) (h : Pos r) : Pos (firstOutL w r) :=
  pos_append _ _ (pos_lit _ (by decide)) (pos_tailF _ (pos_midOutL w r h))

theorem pos_sweepOutL : ∀ (vs : List Nat) (w : Nat) (r : List Nat), Pos r → Pos (sweepOutL w vs r) := by
  intro vs
  induction vs with
  | nil => intro w r h; exact pos_firstOutL w r h
  | cons v vs ih => intro w r h; exact ih v _ (pos_midOutL w r h)

theorem pos_ovfL (a : Nat) (ws : List Nat) : Pos (ovfL a ws) := by
  have p11 : Pos [1, 1] := pos_lit _ (by decide)
  have p121 : Pos [1, 2, 1] := pos_lit _ (by decide)
  have pr : ∀ n, Pos (List.replicate n 2) := fun n => pos_rep n 2 (by decide)
  match a, ws with
  | 0, [] => exact p121
  | a + 1, [] => exact pos_append _ _ p11 (pos_tailF _ (pos_append _ _ (pr a) p11))
  | 0, [w] => exact pos_append _ _ p11 (pos_tailF _ (pos_append _ _ (pr w) p121))
  | 0, w :: v :: vs => exact pos_sweepOutL vs v _ (pos_append _ _ (pr w) p121)
  | a + 1, w :: vs => exact pos_sweepOutL vs w _ (pos_append _ _ (pr a) p11)

theorem pos_midOneL (w : Nat) (r : List Nat) (h : Pos r) : Pos (midOneL w r) :=
  pos_append _ _ (pos_append _ _ (pos_rep _ _ (by decide)) (pos_lit _ (by decide))) (pos_tailF _ (pos_tailF _ h))

theorem pos_midGL (g : Grp) (r : List Nat) (h : Pos r) : Pos (midGL g r) := by
  cases g with
  | n w => exact pos_midOutL w r h
  | o w => exact pos_midOneL w r h

theorem pos_sweepGL : ∀ (hs : List Grp) (g : Grp) (r : List Nat), Pos r → Pos (sweepGL g hs r) := by
  intro hs
  induction hs with
  | nil => intro g r h; exact pos_append _ _ (pos_lit _ (by decide)) (pos_tailF _ (pos_midGL g r h))
  | cons h hs ih => intro g r hr; exact ih h _ (pos_midGL g r hr)

theorem pos_ovfLG (a : Nat) (gs : List Grp) : Pos (ovfLG a gs) := by
  have p11 : Pos [1, 1] := pos_lit _ (by decide)
  have p121 : Pos [1, 2, 1] := pos_lit _ (by decide)
  have p1221 : Pos [1, 2, 2, 1] := pos_lit _ (by decide)
  have pr : ∀ n, Pos (List.replicate n 2) := fun n => pos_rep n 2 (by decide)
  match a, gs with
  | 0, [] => exact pos_ovfL 0 []
  | a + 1, [] => exact pos_ovfL (a + 1) []
  | 0, [.n w] => exact pos_ovfL 0 [w]
  | 0, [.o w] => exact pos_append _ _ p11 (pos_tailF _ (pos_append _ _ (pr w) p1221))
  | 0, .n w :: h :: hs => exact pos_sweepGL hs h _ (pos_append _ _ (pr w) p121)
  | 0, .o w :: h :: hs => exact pos_sweepGL hs h _ (pos_append _ _ (pr w) p1221)
  | a + 1, g :: gs => exact pos_sweepGL gs g _ (pos_append _ _ (pr a) p11)

theorem pos_mrg : ∀ (r : List Nat), Pos r → Pos (mrg r)
  | [], h => h
  | r :: x, h => by
    have hx : Pos x := fun a ha => h a (by simp [ha])
    unfold mrg
    split
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · decide
      · exact pos_mrg x hx a ha
    · split
      · exact pos_tailF x hx
      · exact h

theorem pos_midGL8 (g : G8) (r : List Nat) (h : Pos r) : Pos (midGL8 g r) := by
  have pr : ∀ n, Pos (List.replicate n 2) := fun n => pos_rep n 2 (by decide)
  cases g with
  | n w => exact pos_midOutL w r h
  | o w => exact pos_midOneL w r h
  | t w => exact pos_append _ _ (pos_append _ _ (pr w) (pos_lit _ (by decide))) (pos_mrg r h)
  | h w => exact pos_append _ _ (pos_append _ _ (pr w) (pos_lit _ (by decide))) (pos_tailF _ (pos_mrg r h))

theorem pos_sweepGL8 : ∀ (hs : List G8) (g : G8) (r : List Nat), Pos r → Pos (sweepGL8 g hs r) := by
  intro hs
  induction hs with
  | nil => intro g r h; exact pos_append _ _ (pos_lit _ (by decide)) (pos_tailF _ (pos_midGL8 g r h))
  | cons h hs ih => intro g r hr; exact ih h _ (pos_midGL8 g r hr)

theorem pos_zb8 (g : G8) : Pos (List.replicate (wt8 g) 2 ++ zb8 g) :=
  pos_append _ _ (pos_rep _ _ (by decide)) (by cases g <;> exact pos_lit _ (by simp [zb8]))

theorem pos_ovfLG8 (a : Nat) (gs : List G8) : Pos (ovfLG8 a gs) := by
  match a, gs with
  | a, [] => exact pos_ovfL a []
  | 0, [g] => exact pos_append _ _ (pos_lit _ (by decide)) (pos_tailF _ (pos_zb8 g))
  | 0, g :: h :: hs => exact pos_sweepGL8 hs h _ (pos_zb8 g)
  | a + 1, g :: gs =>
    simp only [ovfLG8]
    exact pos_sweepGL8 gs g _ (pos_append _ _ (pos_rep a 2 (by decide)) (pos_lit [1, 1] (by decide)))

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
    by_cases ha : x.all (fun r => r == 2 || r == 4 || r == 6 || r == 8 || r == 10) = true
    · simp only [ha, ite_true, Option.some.injEq] at h
      subst h
      have h2t : ∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by
        intro r hr
        have := List.all_eq_true.mp ha r hr
        simpa [or_assoc] using this
      exact ⟨pos_ovfLG8 _ _, overflow_law_runs8 x h2t⟩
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
reaches an overflow with a run of 12 or more. -/
theorem never_halts_of_listmap (h : ∀ n, iterL n [1, 2, 1] ≠ none) : ¬ HaltsFromBlank :=
  never_halts_from init 20 [1, 2, 1] blank_lv (pos_lit _ (by decide)) h

/-- The same for the machine started in state B, which by `Twin.lean` halts exactly when the twin
1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD halts from blank tape. -/
theorem never_halts_B_of_listmap (h : ∀ n, iterL n [1, 1] ≠ none) : ¬ Halts trans (TM.blankCfg .B : Config) :=
  never_halts_from _ 5 [1, 1] blankB_lv (pos_lit _ (by decide)) h

end H99198
