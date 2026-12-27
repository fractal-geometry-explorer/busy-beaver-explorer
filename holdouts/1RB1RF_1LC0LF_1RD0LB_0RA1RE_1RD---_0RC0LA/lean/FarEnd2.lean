import FarEnd

/-!
# The far end with 3.3, 2.4 and 3.6 allowed deep (27 December 2026)

In later epochs (start A's fourth, start E's third) the far end of the counter overflows with groups `3.3` deep in the
counter, which `FarEnd.lean` does not allow. Allowing `3.3` deep forces `2.4` (`Rs 3.3`) and `3.6` (`MRs 3.3 3`) too.
This file repeats the near-end and far-end invariant with the deep set `Dset2 = Dset + 3.3, 2.4, 3.6` and the 18 far
shapes `RF2` (the closure, with a far window of 6 groups, of `RF` and of the far parts seen at later overflows;
`py/slot_farD.py` with the larger set). Since 2.4, 3.3 and 3.6 now also begin far shapes, the far part is no longer
found by skipping deep groups: the checks ask for some split into deep groups and a far shape (`splitOK`). The same
results hold: `inv_step2` keeps the invariant pass after pass and `inv_overflow2` gives slot 2.5 or 2.6 at every
overflow from it.
-/

set_option linter.unusedSimpArgs false

namespace U89727

def Dset2 : List Grp := [(2, 1), (2, 2), (2, 3), (2, 5), (3, 4), (3, 5), (3, 7), (4, 3), (3, 3), (2, 4), (3, 6)]

def inD2 (g : Grp) : Bool := Dset2.contains g

def DP2 : List Grp := [(2, 2), (2, 3), (2, 5), (3, 5), (4, 3), (3, 3), (3, 6)]

def RF2 : List (List Grp) :=
  [[(2, 2), (3, 3), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(2, 3), (2, 3), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(2, 3), (2, 3), (3, 5), (3, 5), (2, 6), (1, 4)],
   [(2, 4), (2, 1), (3, 5), (2, 6), (1, 4)],
   [(2, 4), (2, 3), (2, 1), (2, 3), (2, 5), (1, 4)],
   [(2, 4), (3, 5), (2, 1), (2, 6), (1, 4)],
   [(2, 4), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(2, 6), (1, 4)],
   [(2, 7), (2, 3), (2, 1), (2, 1), (2, 6), (1, 4)],
   [(3, 3), (2, 1), (2, 3), (3, 5), (5, 2), (1, 3)],
   [(3, 3), (2, 1), (3, 5), (2, 6), (1, 4)],
   [(3, 3), (2, 3), (2, 1), (2, 1), (2, 6), (1, 4)],
   [(3, 3), (2, 3), (2, 1), (2, 3), (2, 5), (1, 4)],
   [(3, 3), (2, 3), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(3, 3), (3, 5), (2, 1), (2, 6), (1, 4)],
   [(3, 3), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(3, 6), (2, 3), (3, 5), (5, 2), (1, 3)],
   [(3, 6), (3, 5), (2, 6), (1, 4)]]

/-- Some split of `l` into groups of `Dset2` followed by a far shape of `RF2`. -/
def splitOK (l : List Grp) : Bool :=
  (List.range (l.length + 1)).any fun i => (l.take i).all inD2 && RF2.contains (l.drop i)

theorem splitOK_spec (l : List Grp) (h : splitOK l = true) :
    ∃ s fw, l = s ++ fw ∧ (∀ x ∈ s, inD2 x = true) ∧ fw ∈ RF2 := by
  simp only [splitOK, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨i, -, hs, hf⟩ := h
  exact ⟨l.take i, l.drop i, (List.take_append_drop i l).symm, hs, hf⟩

theorem D2_cases (g : Grp) (h : inD2 g = true) : g = (2, 1) ∨ g = (2, 2) ∨ g = (2, 3) ∨ g = (2, 5) ∨
    g = (3, 4) ∨ g = (3, 5) ∨ g = (3, 7) ∨ g = (4, 3) ∨ g = (3, 3) ∨ g = (2, 4) ∨ g = (3, 6) := by
  obtain ⟨p, q⟩ := g
  simp [inD2, Dset2] at h
  simpa using h

theorem DP2_of (g : Grp) (h1 : inD2 g = true) (h2 : isPass g = true) : g ∈ DP2 := by
  rcases D2_cases g h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [isPass, DP2]

theorem D2_nonpass (t : Grp) (h1 : inD2 t = true) (h2 : isPass t = false) :
    t = (2, 1) ∨ t = (3, 4) ∨ t = (3, 7) ∨ t = (2, 4) := by
  rcases D2_cases t h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [isPass]

theorem Rs_D2 (g : Grp) (h1 : inD2 g = true) (h2 : isPass g = true) : ∀ x ∈ Rs g, inD2 x = true := by
  rcases D2_cases g h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp [isPass] at h2) <;> simp [Rs, MRs, inD2, Dset2]

theorem MRs_D2 (g : Grp) (h1 : inD2 g = true) (h2 : isPass g = true) : ∀ x ∈ MRs g 3, inD2 x = true := by
  rcases D2_cases g h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp [isPass] at h2) <;> simp [Rs, MRs, inD2, Dset2]

theorem flatMap_Rs_D2 (l : List Grp) (h1 : ∀ x ∈ l, inD2 x = true) (h2 : ∀ x ∈ l, isPass x = true) :
    ∀ x ∈ l.flatMap Rs, inD2 x = true := by
  intro x hx; simp only [List.mem_flatMap] at hx; obtain ⟨g, hg, hx⟩ := hx
  exact Rs_D2 g (h1 g hg) (h2 g hg) x hx

/-- The carry passes the whole window and stops at a deep group: the window is rewritten by `Rs` (or its last group
merged into a deep `2.1`, `MRs _ 3`), followed by groups of `D` and then the untouched rest `r`. -/
theorem pass_deep2 (e : Nat) (he : e ≠ 0) (w d1 r : List Grp) (t : Grp) (hw : w ≠ [])
    (hwp : ∀ x ∈ w, isPass x = true) (hd1 : ∀ x ∈ d1, isPass x = true) (ht : isPass t = false)
    (hDt : inD2 t = true) (hDd1 : ∀ x ∈ d1, inD2 x = true) (f' : Frame)
    (h : pass ⟨e, w ++ (d1 ++ t :: r)⟩ = some f') :
    f'.e = eNext e ∧ ∃ B, (∀ x ∈ B, inD2 x = true) ∧
      (f'.gs = front e ++ w.flatMap Rs ++ B ++ r ∨
       f'.gs = front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3) ++ B ++ r) := by
  have hT : (w ++ (d1 ++ t :: r)).takeWhile isPass = w ++ d1 := by
    rw [List.takeWhile_append_of_pos hwp, List.takeWhile_append_of_pos hd1]; simp [List.takeWhile_cons, ht]
  have hDr' : (w ++ (d1 ++ t :: r)).dropWhile isPass = t :: r := by
    rw [List.dropWhile_append_of_pos hwp, List.dropWhile_append_of_pos hd1]; simp [List.dropWhile_cons, ht]
  have hwd : w ++ d1 ≠ [] := by simp [hw]
  unfold pass at h
  simp only [he, ite_false, hT, hDr'] at h
  rcases D2_nonpass t hDt ht with rfl | rfl | rfl | rfl
  · -- E-turn at a deep 2.1
    simp only [turn] at h
    simp only [show (2 ≤ 2 ∧ (1 : Nat) = 1) by omega, and_self, ite_true] at h
    rw [splitLast_some_eq _ hwd] at h
    simp only [Option.some.injEq] at h
    subst h
    rw [newEnd_eq]
    refine ⟨rfl, ?_⟩
    by_cases hd0 : d1 = []
    · subst hd0
      refine ⟨[], by simp, Or.inr ?_⟩
      simp
    · refine ⟨d1.dropLast.flatMap Rs ++ MRs (d1.getLastD (0, 0)) 3, ?_, Or.inl ?_⟩
      · have hl : d1.getLastD (0, 0) ∈ d1 := by
          rw [List.getLastD_eq_getLast?]; cases h' : d1.getLast? with
          | none => simp at h'; exact absurd h' hd0
          | some g => simp [List.mem_of_getLast? h']
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact flatMap_Rs_D2 _ (fun y hy => hDd1 y (List.dropLast_subset _ hy))
            (fun y hy => hd1 y (List.dropLast_subset _ hy)) x hx
        · exact MRs_D2 _ (hDd1 _ hl) (hd1 _ hl) x hx
      · obtain ⟨g, hg⟩ : ∃ g, d1.getLast? = some g := by
          cases h' : d1.getLast? with
          | none => simp at h'; exact absurd h' hd0
          | some g => exact ⟨g, rfl⟩
        simp [List.dropLast_append_of_ne_nil hd0, List.getLastD_eq_getLast?, List.getLast?_append, hg]
  · -- C-turn at a deep 3.4
    simp [turn, newEnd_eq] at h
    subst h
    refine ⟨rfl, d1.flatMap Rs ++ [(4, 3)], ?_, Or.inl (by simp)⟩
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact flatMap_Rs_D2 _ hDd1 hd1 x hx
    · decide
  · -- C-turn at a deep 3.7
    simp [turn, newEnd_eq] at h
    subst h
    refine ⟨rfl, d1.flatMap Rs ++ ([(2, 1)] ++ [(4, 3)]), ?_, Or.inl (by simp)⟩
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | (rfl | rfl)
    · exact flatMap_Rs_D2 _ hDd1 hd1 x hx
    · decide
    · decide
  · -- C-turn at a deep 2.4
    simp [turn, newEnd_eq] at h
    subst h
    refine ⟨rfl, d1.flatMap Rs ++ [(3, 3)], ?_, Or.inl (by simp)⟩
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact flatMap_Rs_D2 _ hDd1 hd1 x hx
    · decide

/-- The finite check on each window of `R`. -/
def winOK2 (e : Nat) (w : List Grp) : Bool :=
  e != 0 && !w.isEmpty &&
  (if w.all isPass then
     (R.contains (eNext e, (front e ++ w.flatMap Rs).take 3) &&
      ((front e ++ w.flatMap Rs).drop 3).all inD2) &&
     (R.contains (eNext e, (front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)).take 3) &&
      ((front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)).drop 3).all inD2)
   else match pass ⟨e, w⟩ with
     | none => true
     | some f0 => R.contains (f0.e, f0.gs.take 3) && (f0.gs.drop 3).all inD2)

theorem R_ok2 : R.all (fun s => winOK2 s.1 s.2) = true := by decide

/-- `far` is any rest of the tape beyond the deep groups (the far part with the left part); the carry stops before
it because some deep group does not pass. -/
theorem near_inv2 (f f' : Frame) (w d far : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ d ++ far)
    (hd : ∀ x ∈ d, inD2 x = true) (hstop0 : ∃ x ∈ w ++ d, isPass x = false) (h : pass f = some f') :
    ∃ w' d', (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ far ∧ ∀ x ∈ d', inD2 x = true := by
  have hok : winOK2 f.e w = true := (List.all_eq_true.mp R_ok2) _ hR
  obtain ⟨e, gs⟩ := f
  simp only at hgs hR hok
  subst hgs
  unfold winOK2 at hok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨he, hne⟩, hrest⟩ := hok
  by_cases hall : w.all isPass = true
  · simp only [hall, ite_true] at hrest
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hrest
    obtain ⟨⟨hA1, hA1d⟩, ⟨hA2, hA2d⟩⟩ := hrest
    have hwp : ∀ x ∈ w, isPass x = true := List.all_eq_true.mp hall
    have hstop : ∃ x ∈ d, isPass x = false := by
      obtain ⟨x, hx, hpx⟩ := hstop0
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [hwp x hx] at hpx; cases hpx
      · exact ⟨x, hx, hpx⟩
    have hdw := dropWhile_ne_nil d hstop
    obtain ⟨t, r, htr⟩ : ∃ t r, d.dropWhile isPass = t :: r := by
      cases h' : d.dropWhile isPass with
      | nil => exact absurd h' hdw
      | cons t r => exact ⟨t, r, rfl⟩
    have hdd : d = d.takeWhile isPass ++ t :: r := by rw [← htr, List.takeWhile_append_dropWhile]
    have hd1 : ∀ x ∈ d.takeWhile isPass, isPass x = true := fun x hx => mem_takeWhile hx
    have ht : isPass t = false := by
      have := List.head_dropWhile_not isPass hdw
      simpa [htr] using this
    have hmem : ∀ x ∈ t :: r, x ∈ d := fun x hx => by rw [hdd]; simp [hx]
    have hDd1 : ∀ x ∈ d.takeWhile isPass, inD2 x = true :=
      fun x hx => hd x (by rw [hdd]; exact List.mem_append_left _ hx)
    have hDr : ∀ x ∈ r, inD2 x = true := fun x hx => hd x (hmem x (by simp [hx]))
    have hgs : w ++ d ++ far = w ++ (d.takeWhile isPass ++ t :: (r ++ far)) := by
      conv => lhs; rw [hdd]
      simp
    rw [hgs] at h
    obtain ⟨he', B, hB, hgs'⟩ := pass_deep2 e he w (d.takeWhile isPass) (r ++ far) t hne hwp hd1 ht
      (hd t (hmem t (by simp))) hDd1 f' h
    rcases hgs' with hg | hg
    · refine ⟨(front e ++ w.flatMap Rs).take 3, (front e ++ w.flatMap Rs).drop 3 ++ B ++ r, ?_, ?_, ?_⟩
      · rw [he']; exact hA1
      · rw [hg]; simp only [← List.append_assoc, List.take_append_drop]
      · intro x hx; simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hA1d x hx
        · exact hB x hx
        · exact hDr x hx
    · refine ⟨(front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)).take 3,
        (front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)).drop 3 ++ B ++ r, ?_, ?_, ?_⟩
      · rw [he']; exact hA2
      · rw [hg]; simp only [← List.append_assoc, List.take_append_drop]
      · intro x hx; simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hA2d x hx
        · exact hB x hx
        · exact hDr x hx
  · simp only [hall, ite_false, Bool.false_eq_true] at hrest
    have hw : ∃ x ∈ w, isPass x = false := by
      refine Classical.byContradiction fun hc => ?_
      apply hall
      rw [List.all_eq_true]
      intro x hx
      cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hc
      · rfl
    rw [List.append_assoc, pass_window e w (d ++ far) hw] at h
    cases hp : pass ⟨e, w⟩ with
    | none => simp [hp] at h
    | some f0 =>
      simp only [hp, Option.map_some, Option.some.injEq] at h hrest
      subst h
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hrest
      refine ⟨f0.gs.take 3, f0.gs.drop 3 ++ d, hrest.1, by simp only [← List.append_assoc, List.take_append_drop], ?_⟩
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hrest.2 x hx
      · exact hd x hx

def farOK2 (fw : List Grp) : Bool :=
  DP2.all fun g =>
    match pass ⟨1, g :: fw⟩ with
    | none => slotOK fw
    | some f0 => f0.e == 3 && splitOK f0.gs

theorem RF2_ok : RF2.all farOK2 = true := by decide

theorem far_step2 (f f' : Frame) (u0 fw : List Grp) (g : Grp) (he : f.e ≠ 0)
    (hgs : f.gs = u0 ++ g :: fw) (hu : ∀ x ∈ u0, isPass x = true) (hDg : inD2 g = true) (hg : isPass g = true)
    (hfw : fw ∈ RF2) (h : pass f = some f') :
    f'.e = eNext f.e ∧ ∃ s fw', f'.gs = front f.e ++ u0.flatMap Rs ++ s ++ fw' ∧ (∀ x ∈ s, inD2 x = true) ∧
      fw' ∈ RF2 := by
  obtain ⟨e, gs⟩ := f
  simp only at hgs he ⊢
  subst hgs
  rw [pass_prefix e he u0 fw g hu hg] at h
  have hok : farOK2 fw = true := List.all_eq_true.mp RF2_ok fw hfw
  have hgD := DP2_of g hDg hg
  unfold farOK2 at hok
  have := List.all_eq_true.mp hok g hgD
  cases hp : pass ⟨1, g :: fw⟩ with
  | none => simp [hp] at h
  | some f0 =>
    simp only [hp, Option.map_some, Option.some.injEq] at h this
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨s, fw', hs, hsD, hfw'⟩ := splitOK_spec _ this.2
    refine ⟨rfl, s, fw', ?_, hsD, hfw'⟩
    simp [hs]

theorem far_overflow2 (f : Frame) (u0 fw : List Grp) (g : Grp) (he : f.e ≠ 0)
    (hgs : f.gs = u0 ++ g :: fw) (hu : ∀ x ∈ u0, isPass x = true) (hDg : inD2 g = true) (hg : isPass g = true)
    (hfw : fw ∈ RF2) (h : pass f = none) : slotOK fw = true := by
  obtain ⟨e, gs⟩ := f
  simp only at hgs he
  subst hgs
  rw [pass_prefix e he u0 fw g hu hg] at h
  have hok : farOK2 fw = true := List.all_eq_true.mp RF2_ok fw hfw
  unfold farOK2 at hok
  have := List.all_eq_true.mp hok g (DP2_of g hDg hg)
  cases hp : pass ⟨1, g :: fw⟩ with
  | none => simpa [hp] using this
  | some f0 => simp [hp] at h

/-- The whole invariant between overflows: near window of `R`, a nonempty deep part in `D`, far part in `RF2`. One pass
keeps it, except that the deep part may become empty (the run's deep part only grows; this is not proved here). -/
theorem step_inv2 (f f' : Frame) (w d fw : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ d ++ fw)
    (hd : ∀ x ∈ d, inD2 x = true) (hdne : d ≠ []) (hfw : fw ∈ RF2) (h : pass f = some f') :
    ∃ w' d' fw', (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ fw' ∧ (∀ x ∈ d', inD2 x = true) ∧ fw' ∈ RF2 := by
  by_cases hstop : ∃ x ∈ w ++ d, isPass x = false
  · obtain ⟨w', d', h1, h2, h3⟩ := near_inv2 f f' w d fw hR hgs hd hstop h
    exact ⟨w', d', fw, h1, h2, h3, hfw⟩
  · have hall : ∀ x ∈ w ++ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    have hok : winOK2 f.e w = true := (List.all_eq_true.mp R_ok2) _ hR
    unfold winOK2 at hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨he, hne⟩, hrest⟩ := hok
    have hwall : w.all isPass = true :=
      List.all_eq_true.mpr fun x hx => hall x (List.mem_append_left _ hx)
    simp only [hwall, ite_true, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hrest
    obtain ⟨⟨hA1, hA1d⟩, _⟩ := hrest
    obtain ⟨d0, g, rfl⟩ : ∃ d0 g, d = d0 ++ [g] := by
      rcases List.eq_nil_or_concat d with h0 | ⟨L, b, hL⟩
      · exact absurd h0 hdne
      · exact ⟨L, b, by rw [hL, List.concat_eq_append]⟩
    have hgs' : f.gs = (w ++ d0) ++ g :: fw := by rw [hgs]; simp
    have hu : ∀ x ∈ w ++ d0, isPass x = true := fun x hx => hall x (by simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
    have hgD : inD2 g = true := hd g (by simp)
    have hgP : isPass g = true := hall g (by simp)
    obtain ⟨he', s, fw', hgs'', hs, hfw'⟩ := far_step2 f f' (w ++ d0) fw g he hgs' hu hgD hgP hfw h
    refine ⟨(front f.e ++ w.flatMap Rs).take 3, (front f.e ++ w.flatMap Rs).drop 3 ++ d0.flatMap Rs ++ s, fw',
      by rw [he']; exact hA1, ?_, ?_, hfw'⟩
    · rw [hgs'']; simp only [List.flatMap_append, ← List.append_assoc, List.take_append_drop]
    · intro x hx; simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hA1d x hx
      · exact flatMap_Rs_D2 d0 (fun y hy => hd y (by simp [hy])) (fun y hy => hu y (by simp [hy])) x hx
      · exact hs x hx

/-! ## The invariant without a deep part, and every overflow

`step_inv2` needs the deep part to be nonempty, because the carry that passes everything reaches the far part through a
deep group.  When the deep part is empty, the window sits right on the far part, and the tape is one of finitely many
(`R` × `RF2`).  `emptyOK2` checks them all: the pass either is an overflow with slot 2.5 or 2.6, or gives again a window
of `R`, groups of `D` and a far part of `RF2`.  So the invariant "window of `R`, any deep part in `D`, far part in `RF2`"
holds pass after pass (`inv_step2`), and whenever the pass is undefined, the slot is 2.5 or 2.6 (`inv_overflow2`). -/

def emptyOK2 (e : Nat) (w : List Grp) : Bool :=
  !(w.all isPass) || RF2.all fun fw =>
    match pass ⟨e, w ++ fw⟩ with
    | none => slotOK fw
    | some f0 => R.contains (f0.e, f0.gs.take 3) && splitOK (f0.gs.drop 3)

theorem R_empty_ok2 : R.all (fun s => emptyOK2 s.1 s.2) = true := by decide

theorem R_inD2 : R.all (fun s => s.2.all inD2) = true := by decide

/-- The deep part may be empty: then the far part follows the window directly. -/
theorem empty_step2 (f f' : Frame) (w fw : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ fw)
    (hw : ∀ x ∈ w, isPass x = true) (hfw : fw ∈ RF2) (h : pass f = some f') :
    ∃ w' d' fw', (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ fw' ∧ (∀ x ∈ d', inD2 x = true) ∧ fw' ∈ RF2 := by
  have hok : emptyOK2 f.e w = true := (List.all_eq_true.mp R_empty_ok2) _ hR
  obtain ⟨e, gs⟩ := f
  simp only at hgs hok
  subst hgs
  have hwall : w.all isPass = true := List.all_eq_true.mpr hw
  simp only [emptyOK2, hwall, Bool.not_true, Bool.false_or, List.all_eq_true] at hok
  have := hok fw hfw
  rw [h] at this
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  obtain ⟨s, fw', hs, hsD, hfw'⟩ := splitOK_spec _ this.2
  refine ⟨f'.gs.take 3, s, fw', this.1, ?_, hsD, hfw'⟩
  rw [List.append_assoc, ← hs, List.take_append_drop]

theorem empty_overflow2 (f : Frame) (w fw : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ fw)
    (hw : ∀ x ∈ w, isPass x = true) (hfw : fw ∈ RF2) (h : pass f = none) : slotOK fw = true := by
  have hok : emptyOK2 f.e w = true := (List.all_eq_true.mp R_empty_ok2) _ hR
  obtain ⟨e, gs⟩ := f
  simp only at hgs hok
  subst hgs
  have hwall : w.all isPass = true := List.all_eq_true.mpr hw
  simp only [emptyOK2, hwall, Bool.not_true, Bool.false_or, List.all_eq_true] at hok
  have := hok fw hfw
  rwa [h] at this

/-- A carry that meets a group of `D` that does not pass always turns: the pass is defined. -/
theorem pass_some_of_stop2 (e : Nat) (he : e ≠ 0) (l far : List Grp) (hl : ∀ x ∈ l, inD2 x = true)
    (hs : ∃ x ∈ l, isPass x = false) : pass ⟨e, l ++ far⟩ ≠ none := by
  obtain ⟨_, h2⟩ := takeWhile_append_stop (p := isPass) l far hs
  have hdw := dropWhile_ne_nil l hs
  obtain ⟨t, r, htr⟩ : ∃ t r, l.dropWhile isPass = t :: r := by
    cases h' : l.dropWhile isPass with
    | nil => exact absurd h' hdw
    | cons t r => exact ⟨t, r, rfl⟩
  have ht : isPass t = false := by
    have := List.head_dropWhile_not isPass hdw
    simpa [htr] using this
  have htl : t ∈ l := by
    have hdd : l = l.takeWhile isPass ++ t :: r := by rw [← htr, List.takeWhile_append_dropWhile]
    rw [hdd]; simp
  have hturn : turn ((l ++ far).dropWhile isPass) ≠ none := by
    rw [h2, htr]
    rcases D2_nonpass t (hl t htl) ht with rfl | rfl | rfl | rfl <;> simp [turn]
  unfold pass
  simp only [he, ite_false]
  split
  · rename_i hn; exact absurd hn hturn
  · simp
  · split <;> simp

/-- The invariant between overflows, with any deep part (empty or not). -/
theorem inv_step2 (f f' : Frame) (w d fw : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ d ++ fw)
    (hd : ∀ x ∈ d, inD2 x = true) (hfw : fw ∈ RF2) (h : pass f = some f') :
    ∃ w' d' fw', (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ fw' ∧ (∀ x ∈ d', inD2 x = true) ∧ fw' ∈ RF2 := by
  by_cases hdne : d = []
  · subst hdne
    by_cases hstop : ∃ x ∈ w ++ [], isPass x = false
    · obtain ⟨w', d', h1, h2, h3⟩ := near_inv2 f f' w [] fw hR hgs (by simp) hstop h
      exact ⟨w', d', fw, h1, h2, h3, hfw⟩
    · have hw : ∀ x ∈ w, isPass x = true := by
        intro x hx; cases hpx : isPass x
        · exact absurd ⟨x, by simpa using hx, hpx⟩ hstop
        · rfl
      exact empty_step2 f f' w fw hR (by simpa using hgs) hw hfw h
  · exact step_inv2 f f' w d fw hR hgs hd hdne hfw h

/-- From the invariant, every overflow (the pass undefined) has slot 2.5 or 2.6 under the leftmost 1.4. -/
theorem inv_overflow2 (f : Frame) (w d fw : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ d ++ fw)
    (hd : ∀ x ∈ d, inD2 x = true) (hfw : fw ∈ RF2) (h : pass f = none) : slotOK fw = true := by
  have hok : winOK2 f.e w = true := (List.all_eq_true.mp R_ok2) _ hR
  have he : f.e ≠ 0 := by
    unfold winOK2 at hok
    simp only [Bool.and_eq_true, bne_iff_ne] at hok
    exact hok.1.1
  have hwD : ∀ x ∈ w, inD2 x = true := List.all_eq_true.mp ((List.all_eq_true.mp R_inD2) _ hR)
  by_cases hstop : ∃ x ∈ w ++ d, isPass x = false
  · exfalso
    have hl : ∀ x ∈ w ++ d, inD2 x = true := by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hwD x hx
      · exact hd x hx
    obtain ⟨e, gs⟩ := f
    simp only at hgs he
    subst hgs
    exact pass_some_of_stop2 e he (w ++ d) fw hl hstop h
  · have hall : ∀ x ∈ w ++ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    by_cases hdne : d = []
    · subst hdne
      exact empty_overflow2 f w fw hR (by simpa using hgs) (fun x hx => hall x (by simp [hx])) hfw h
    · obtain ⟨d0, g, rfl⟩ : ∃ d0 g, d = d0 ++ [g] := by
        rcases List.eq_nil_or_concat d with h0 | ⟨L, b, hL⟩
        · exact absurd h0 hdne
        · exact ⟨L, b, by rw [hL, List.concat_eq_append]⟩
      have hgs' : f.gs = (w ++ d0) ++ g :: fw := by rw [hgs]; simp
      exact far_overflow2 f (w ++ d0) fw g he hgs'
        (fun x hx => hall x (by simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx]))
        (hd g (by simp)) (hall g (by simp)) hfw h

/-- The invariant as a predicate on frames. -/
def Inv2 (f : Frame) : Prop :=
  ∃ w d fw, (f.e, w) ∈ R ∧ f.gs = w ++ d ++ fw ∧ (∀ x ∈ d, inD2 x = true) ∧ fw ∈ RF2

/-- From a frame of the invariant, for any number j of passes: either all j passes are defined and the frame is
again in the invariant, or an earlier pass is an overflow, from a frame of the invariant, with slot 2.5 or 2.6. -/
theorem inv_iter2 (f : Frame) (hf : Inv2 f) (j : Nat) :
    (∃ f', passIter j f = some f' ∧ Inv2 f') ∨
    (∃ i < j, ∃ f', passIter i f = some f' ∧ Inv2 f' ∧ pass f' = none ∧
      ∃ w d fw, (f'.e, w) ∈ R ∧ f'.gs = w ++ d ++ fw ∧ (∀ x ∈ d, inD2 x = true) ∧ fw ∈ RF2 ∧ slotOK fw = true) := by
  induction j generalizing f with
  | zero => exact Or.inl ⟨f, rfl, hf⟩
  | succ j ih =>
    obtain ⟨w, d, fw, hR, hgs, hd, hfw⟩ := hf
    cases hp : pass f with
    | none =>
      exact Or.inr ⟨0, by omega, f, rfl, ⟨w, d, fw, hR, hgs, hd, hfw⟩, hp,
        w, d, fw, hR, hgs, hd, hfw, inv_overflow2 f w d fw hR hgs hd hfw hp⟩
    | some f1 =>
      have h1 : Inv2 f1 := inv_step2 f f1 w d fw hR hgs hd hfw hp
      rcases ih f1 h1 with ⟨f', h', hf'⟩ | ⟨i, hi, f', h', rest⟩
      · exact Or.inl ⟨f', by simp [passIter, hp, h'], hf'⟩
      · exact Or.inr ⟨i + 1, by omega, f', by simp [passIter, hp, h'], rest⟩

end U89727
