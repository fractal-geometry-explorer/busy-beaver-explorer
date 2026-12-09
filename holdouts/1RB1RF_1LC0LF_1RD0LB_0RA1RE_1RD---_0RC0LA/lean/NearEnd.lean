import Slot

/-!
# The near end keeps the deep body in D (counter-of-counters thread, front/HALTS_IFF.md)

`D` is the set of groups seen 6 or more groups from the far end in the run to 3·10^9 steps.  `R` is the closure of the
near windows (end `e`, three nearest groups) of the real run under the pass with any deep carry beyond the window
(halt/leanwin.py).  `near_inv`: if the tape is a window of `R`, then groups of `D`, then any far part, and the carry
stops before the far part (some group of the window or the deep part does not pass), then after the pass the tape is again a window of `R`,
groups of `D` and the same far part.
-/

set_option linter.unusedSimpArgs false

namespace H89727

def Dset : List Grp := [(2, 1), (2, 2), (2, 3), (2, 5), (3, 4), (3, 5), (3, 7), (4, 3)]

def R : List (Nat × List Grp) :=
  [(1, [(2, 2), (2, 2), (2, 2)]),
   (1, [(2, 2), (2, 2), (2, 3)]),
   (1, [(2, 2), (2, 2), (2, 5)]),
   (1, [(2, 2), (2, 2), (3, 4)]),
   (1, [(2, 2), (2, 3), (2, 2)]),
   (1, [(2, 2), (2, 5), (2, 1)]),
   (1, [(2, 2), (3, 4), (3, 4)]),
   (1, [(2, 3), (2, 2), (2, 2)]),
   (3, [(2, 2), (2, 1), (3, 4)]),
   (3, [(2, 2), (2, 2), (2, 1)]),
   (3, [(2, 2), (2, 2), (2, 2)]),
   (3, [(2, 2), (2, 2), (2, 3)]),
   (3, [(2, 2), (2, 2), (3, 4)]),
   (3, [(2, 2), (2, 2), (3, 5)]),
   (3, [(2, 2), (2, 2), (4, 3)]),
   (3, [(2, 2), (2, 3), (2, 2)]),
   (3, [(2, 2), (2, 3), (3, 4)]),
   (3, [(2, 2), (4, 3), (3, 4)]),
   (3, [(2, 3), (2, 2), (2, 2)]),
   (3, [(2, 3), (2, 2), (3, 4)]),
   (4, [(2, 2), (2, 2), (2, 2)])]

theorem takeWhile_append_stop {p : Grp → Bool} : ∀ (w d : List Grp), (∃ x ∈ w, p x = false) →
    (w ++ d).takeWhile p = w.takeWhile p ∧ (w ++ d).dropWhile p = w.dropWhile p ++ d
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | x :: w, d, ⟨y, hy, hpy⟩ => by
    by_cases hx : p x = true
    · have hw : ∃ z ∈ w, p z = false := by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [hx] at hpy; cases hpy
        · exact ⟨y, hy, hpy⟩
      obtain ⟨h1, h2⟩ := takeWhile_append_stop w d hw
      simp [List.takeWhile_cons, List.dropWhile_cons, hx, h1, h2]
    · simp at hx; simp [List.takeWhile_cons, List.dropWhile_cons, hx]

theorem dropWhile_ne_nil {p : Grp → Bool} : ∀ (w : List Grp), (∃ x ∈ w, p x = false) → w.dropWhile p ≠ []
  | [], ⟨_, hx, _⟩ => by simp at hx
  | x :: w, ⟨y, hy, hpy⟩ => by
    by_cases hx : p x = true
    · have hw : ∃ z ∈ w, p z = false := by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [hx] at hpy; cases hpy
        · exact ⟨y, hy, hpy⟩
      simp only [List.dropWhile_cons, hx, ite_true]; exact dropWhile_ne_nil w hw
    · simp at hx; simp [List.dropWhile_cons, hx]

/-- A carry that stops inside the window `w` does not look at the groups after it. -/
theorem pass_window (e : Nat) (w d : List Grp) (hw : ∃ x ∈ w, isPass x = false) :
    pass ⟨e, w ++ d⟩ = (pass ⟨e, w⟩).map (fun f => ⟨f.e, f.gs ++ d⟩) := by
  obtain ⟨h1, h2⟩ := takeWhile_append_stop w d hw
  have hne := dropWhile_ne_nil w hw
  unfold pass
  simp only [h1, h2]
  split
  · rfl
  · obtain ⟨⟨p, q⟩, r, hc⟩ : ∃ t r, w.dropWhile isPass = t :: r := by
      cases h : w.dropWhile isPass with
      | nil => exact absurd h hne
      | cons t r => exact ⟨t, r, rfl⟩
    rw [hc]
    simp only [List.cons_append, turn]
    by_cases hE : 2 ≤ p ∧ q = 1
    · simp only [hE, and_self, ite_true]
      split <;> simp [newEnd] <;> split <;> simp
    · simp only [hE, ite_false]
      by_cases hC : 2 ≤ p ∧ 4 ≤ q ∧ q % 3 = 1
      · simp only [hC, and_self, ite_true, newEnd]; split <;> simp
      · simp [hC]

def inD (g : Grp) : Bool := Dset.contains g

def front (e : Nat) : List Grp := if e = 1 then [] else [(2, e - 1)]

def eNext (e : Nat) : Nat := if e = 1 then 3 else 1

theorem newEnd_eq (e : Nat) (gs : List Grp) : newEnd e gs = (eNext e, front e ++ gs) := by
  unfold newEnd eNext front; split <;> simp

theorem splitLast_some_eq : ∀ (l : List Grp), l ≠ [] → splitLast l = some (l.dropLast, l.getLastD (0, 0))
  | [], h => absurd rfl h
  | [g], _ => rfl
  | g :: h :: gs, _ => by
    have ih := splitLast_some_eq (h :: gs) (by simp)
    simp only [splitLast, ih, Option.map_some]
    simp [List.dropLast, List.getLastD]

theorem D_cases (g : Grp) (h : inD g = true) : g = (2, 1) ∨ g = (2, 2) ∨ g = (2, 3) ∨ g = (2, 5) ∨
    g = (3, 4) ∨ g = (3, 5) ∨ g = (3, 7) ∨ g = (4, 3) := by
  obtain ⟨p, q⟩ := g
  simp [inD, Dset] at h
  simpa using h

theorem D_nonpass (t : Grp) (h1 : inD t = true) (h2 : isPass t = false) :
    t = (2, 1) ∨ t = (3, 4) ∨ t = (3, 7) := by
  rcases D_cases t h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [isPass]

theorem Rs_D (g : Grp) (h1 : inD g = true) (h2 : isPass g = true) : ∀ x ∈ Rs g, inD x = true := by
  rcases D_cases g h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp [isPass] at h2) <;> simp [Rs, MRs, inD, Dset]

theorem MRs_D (g : Grp) (h1 : inD g = true) (h2 : isPass g = true) : ∀ x ∈ MRs g 3, inD x = true := by
  rcases D_cases g h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp [isPass] at h2) <;> simp [Rs, MRs, inD, Dset]

theorem flatMap_Rs_D (l : List Grp) (h1 : ∀ x ∈ l, inD x = true) (h2 : ∀ x ∈ l, isPass x = true) :
    ∀ x ∈ l.flatMap Rs, inD x = true := by
  intro x hx; simp only [List.mem_flatMap] at hx; obtain ⟨g, hg, hx⟩ := hx
  exact Rs_D g (h1 g hg) (h2 g hg) x hx

/-- The carry passes the whole window and stops at a deep group: the window is rewritten by `Rs` (or its last group
merged into a deep `2.1`, `MRs _ 3`), followed by groups of `D` and then the untouched rest `r`. -/
theorem pass_deep (e : Nat) (he : e ≠ 0) (w d1 r : List Grp) (t : Grp) (hw : w ≠ [])
    (hwp : ∀ x ∈ w, isPass x = true) (hd1 : ∀ x ∈ d1, isPass x = true) (ht : isPass t = false)
    (hDt : inD t = true) (hDd1 : ∀ x ∈ d1, inD x = true) (f' : Frame)
    (h : pass ⟨e, w ++ (d1 ++ t :: r)⟩ = some f') :
    f'.e = eNext e ∧ ∃ B, (∀ x ∈ B, inD x = true) ∧
      (f'.gs = front e ++ w.flatMap Rs ++ B ++ r ∨
       f'.gs = front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3) ++ B ++ r) := by
  have hT : (w ++ (d1 ++ t :: r)).takeWhile isPass = w ++ d1 := by
    rw [List.takeWhile_append_of_pos hwp, List.takeWhile_append_of_pos hd1]; simp [List.takeWhile_cons, ht]
  have hDr' : (w ++ (d1 ++ t :: r)).dropWhile isPass = t :: r := by
    rw [List.dropWhile_append_of_pos hwp, List.dropWhile_append_of_pos hd1]; simp [List.dropWhile_cons, ht]
  have hwd : w ++ d1 ≠ [] := by simp [hw]
  unfold pass at h
  simp only [he, ite_false, hT, hDr'] at h
  rcases D_nonpass t hDt ht with rfl | rfl | rfl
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
        · exact flatMap_Rs_D _ (fun y hy => hDd1 y (List.dropLast_subset _ hy))
            (fun y hy => hd1 y (List.dropLast_subset _ hy)) x hx
        · exact MRs_D _ (hDd1 _ hl) (hd1 _ hl) x hx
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
    · exact flatMap_Rs_D _ hDd1 hd1 x hx
    · decide
  · -- C-turn at a deep 3.7
    simp [turn, newEnd_eq] at h
    subst h
    refine ⟨rfl, d1.flatMap Rs ++ ([(2, 1)] ++ [(4, 3)]), ?_, Or.inl (by simp)⟩
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | (rfl | rfl)
    · exact flatMap_Rs_D _ hDd1 hd1 x hx
    · decide
    · decide

/-- The finite check on each window of `R`. -/
def winOK (e : Nat) (w : List Grp) : Bool :=
  e != 0 && !w.isEmpty &&
  (if w.all isPass then
     (R.contains (eNext e, (front e ++ w.flatMap Rs).take 3) &&
      ((front e ++ w.flatMap Rs).drop 3).all inD) &&
     (R.contains (eNext e, (front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)).take 3) &&
      ((front e ++ (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)).drop 3).all inD)
   else match pass ⟨e, w⟩ with
     | none => true
     | some f0 => R.contains (f0.e, f0.gs.take 3) && (f0.gs.drop 3).all inD)

theorem R_ok : R.all (fun s => winOK s.1 s.2) = true := by decide

/-- `far` is any rest of the tape beyond the deep groups (the far part with the left part); the carry stops before
it because some deep group does not pass. -/
theorem near_inv (f f' : Frame) (w d far : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ d ++ far)
    (hd : ∀ x ∈ d, inD x = true) (hstop0 : ∃ x ∈ w ++ d, isPass x = false) (h : pass f = some f') :
    ∃ w' d', (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ far ∧ ∀ x ∈ d', inD x = true := by
  have hok : winOK f.e w = true := (List.all_eq_true.mp R_ok) _ hR
  obtain ⟨e, gs⟩ := f
  simp only at hgs hR hok
  subst hgs
  unfold winOK at hok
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
    have hDd1 : ∀ x ∈ d.takeWhile isPass, inD x = true :=
      fun x hx => hd x (by rw [hdd]; exact List.mem_append_left _ hx)
    have hDr : ∀ x ∈ r, inD x = true := fun x hx => hd x (hmem x (by simp [hx]))
    have hgs : w ++ d ++ far = w ++ (d.takeWhile isPass ++ t :: (r ++ far)) := by
      conv => lhs; rw [hdd]
      simp
    rw [hgs] at h
    obtain ⟨he', B, hB, hgs'⟩ := pass_deep e he w (d.takeWhile isPass) (r ++ far) t hne hwp hd1 ht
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

end H89727
