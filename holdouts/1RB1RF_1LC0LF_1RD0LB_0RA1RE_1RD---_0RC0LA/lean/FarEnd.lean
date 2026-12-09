import NearEnd

/-!
# The far end of the counter (counter-of-counters thread, front/HALTS_IFF.md)

The far part of the tape, up to and including its last group outside `D`, is one of the 14 lists of `RF` (nearest
group first; the closure of the real run's far parts, halt/farcanon.py).  `far_step`: when a carry passes every
nearer group (all in `D`) and reaches the far part, the far part is again in `RF`, and the groups the carry leaves
between it and the rest lie in `D`.  `far_overflow`: when the pass is undefined there (an overflow), the group
right after the leftmost `1.4` (the slot) is 2.5 or 2.6.
-/

set_option linter.unusedSimpArgs false

namespace H89727

def RF : List (List Grp) :=
  [[(2, 4), (2, 1), (3, 5), (2, 6), (1, 4)],
   [(2, 4), (2, 3), (2, 1), (2, 3), (2, 5), (1, 4)],
   [(2, 4), (3, 5), (2, 1), (2, 6), (1, 4)],
   [(2, 4), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(2, 6), (1, 4)],
   [(2, 7), (2, 3), (2, 1), (2, 1), (2, 6), (1, 4)],
   [(3, 3), (2, 1), (2, 3), (3, 5), (5, 2), (1, 3)],
   [(3, 3), (2, 1), (3, 5), (2, 6), (1, 4)],
   [(3, 3), (2, 3), (2, 1), (2, 1), (2, 6), (1, 4)],
   [(3, 3), (2, 3), (2, 1), (2, 3), (2, 5), (1, 4)],
   [(3, 3), (3, 5), (2, 1), (2, 6), (1, 4)],
   [(3, 3), (3, 5), (2, 3), (2, 5), (1, 4)],
   [(3, 6), (2, 3), (3, 5), (5, 2), (1, 3)],
   [(3, 6), (3, 5), (2, 6), (1, 4)]]

def DP : List Grp := [(2, 2), (2, 3), (2, 5), (3, 5), (4, 3)]

theorem DP_of (g : Grp) (h1 : inD g = true) (h2 : isPass g = true) : g ∈ DP := by
  rcases D_cases g h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [isPass, DP]

/-- The slot: the second farthest group, under a leftmost 1.4. -/
def slotOK (fw : List Grp) : Bool :=
  match fw.reverse with
  | (1, 4) :: s :: _ => s == (2, 5) || s == (2, 6)
  | _ => false

def farOK (fw : List Grp) : Bool :=
  DP.all fun g =>
    match pass ⟨1, g :: fw⟩ with
    | none => slotOK fw
    | some f0 => f0.e == 3 && RF.contains (f0.gs.dropWhile inD)

theorem RF_ok : RF.all farOK = true := by decide

theorem splitLast_append_cons (u0 T : List Grp) (hT : T ≠ []) :
    splitLast (u0 ++ T) = (splitLast T).map (fun x => (u0 ++ x.1, x.2)) := by
  rw [splitLast_some_eq _ (by simp [hT]), splitLast_some_eq _ hT]
  simp [List.dropLast_append_of_ne_nil hT, List.getLastD_eq_getLast?, List.getLast?_append]
  obtain ⟨g, hg⟩ : ∃ g, T.getLast? = some g := by
    cases h' : T.getLast? with
    | none => simp at h'; exact absurd h' hT
    | some g => exact ⟨g, rfl⟩
  simp [hg]

/-- Nearer passing groups only add their `Rs` images and the end: the pass over `u0 ++ g :: fw` is the pass over
`g :: fw` (with end 1) behind them. -/
theorem pass_prefix (e : Nat) (he : e ≠ 0) (u0 fw : List Grp) (g : Grp) (hu : ∀ x ∈ u0, isPass x = true)
    (hg : isPass g = true) :
    pass ⟨e, u0 ++ g :: fw⟩ =
      (pass ⟨1, g :: fw⟩).map (fun f => ⟨eNext e, front e ++ u0.flatMap Rs ++ f.gs⟩) := by
  have hT : (u0 ++ g :: fw).takeWhile isPass = u0 ++ (g :: fw).takeWhile isPass := List.takeWhile_append_of_pos hu
  have hD : (u0 ++ g :: fw).dropWhile isPass = (g :: fw).dropWhile isPass := List.dropWhile_append_of_pos hu
  have hne : (g :: fw).takeWhile isPass ≠ [] := by simp [List.takeWhile_cons, hg]
  unfold pass
  simp only [he, ite_false, hT, hD, show (1 : Nat) ≠ 0 by omega]
  split
  · simp
  · rename_i out hturn
    simp [newEnd_eq, eNext, front, List.flatMap_append]
  · rename_i P r hturn
    rw [splitLast_append_cons _ _ hne]
    obtain ⟨a, x, hax⟩ := splitLast_some ((g :: fw).takeWhile isPass) hne
    rw [hax]
    simp [newEnd_eq, eNext, front, List.flatMap_append]

theorem far_step (f f' : Frame) (u0 fw : List Grp) (g : Grp) (he : f.e ≠ 0)
    (hgs : f.gs = u0 ++ g :: fw) (hu : ∀ x ∈ u0, isPass x = true) (hDg : inD g = true) (hg : isPass g = true)
    (hfw : fw ∈ RF) (h : pass f = some f') :
    f'.e = eNext f.e ∧ ∃ s fw', f'.gs = front f.e ++ u0.flatMap Rs ++ s ++ fw' ∧ (∀ x ∈ s, inD x = true) ∧
      fw' ∈ RF := by
  obtain ⟨e, gs⟩ := f
  simp only at hgs he ⊢
  subst hgs
  rw [pass_prefix e he u0 fw g hu hg] at h
  have hok : farOK fw = true := List.all_eq_true.mp RF_ok fw hfw
  have hgD := DP_of g hDg hg
  unfold farOK at hok
  have := List.all_eq_true.mp hok g hgD
  cases hp : pass ⟨1, g :: fw⟩ with
  | none => simp [hp] at h
  | some f0 =>
    simp only [hp, Option.map_some, Option.some.injEq] at h this
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    refine ⟨rfl, f0.gs.takeWhile inD, f0.gs.dropWhile inD, ?_, fun x hx => mem_takeWhile hx, this.2⟩
    simp [List.takeWhile_append_dropWhile]

theorem far_overflow (f : Frame) (u0 fw : List Grp) (g : Grp) (he : f.e ≠ 0)
    (hgs : f.gs = u0 ++ g :: fw) (hu : ∀ x ∈ u0, isPass x = true) (hDg : inD g = true) (hg : isPass g = true)
    (hfw : fw ∈ RF) (h : pass f = none) : slotOK fw = true := by
  obtain ⟨e, gs⟩ := f
  simp only at hgs he
  subst hgs
  rw [pass_prefix e he u0 fw g hu hg] at h
  have hok : farOK fw = true := List.all_eq_true.mp RF_ok fw hfw
  unfold farOK at hok
  have := List.all_eq_true.mp hok g (DP_of g hDg hg)
  cases hp : pass ⟨1, g :: fw⟩ with
  | none => simpa [hp] using this
  | some f0 => simp [hp] at h

/-- The whole invariant between overflows: near window of `R`, a nonempty deep part in `D`, far part in `RF`. One pass
keeps it, except that the deep part may become empty (the run's deep part only grows; this is not proved here). -/
theorem step_inv (f f' : Frame) (w d fw : List Grp) (hR : (f.e, w) ∈ R) (hgs : f.gs = w ++ d ++ fw)
    (hd : ∀ x ∈ d, inD x = true) (hdne : d ≠ []) (hfw : fw ∈ RF) (h : pass f = some f') :
    ∃ w' d' fw', (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ fw' ∧ (∀ x ∈ d', inD x = true) ∧ fw' ∈ RF := by
  by_cases hstop : ∃ x ∈ w ++ d, isPass x = false
  · obtain ⟨w', d', h1, h2, h3⟩ := near_inv f f' w d fw hR hgs hd hstop h
    exact ⟨w', d', fw, h1, h2, h3, hfw⟩
  · have hall : ∀ x ∈ w ++ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    have hok : winOK f.e w = true := (List.all_eq_true.mp R_ok) _ hR
    unfold winOK at hok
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
    have hgD : inD g = true := hd g (by simp)
    have hgP : isPass g = true := hall g (by simp)
    obtain ⟨he', s, fw', hgs'', hs, hfw'⟩ := far_step f f' (w ++ d0) fw g he hgs' hu hgD hgP hfw h
    refine ⟨(front f.e ++ w.flatMap Rs).take 3, (front f.e ++ w.flatMap Rs).drop 3 ++ d0.flatMap Rs ++ s, fw',
      by rw [he']; exact hA1, ?_, ?_, hfw'⟩
    · rw [hgs'']; simp only [List.flatMap_append, ← List.append_assoc, List.take_append_drop]
    · intro x hx; simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hA1d x hx
      · exact flatMap_Rs_D d0 (fun y hy => hd y (by simp [hy])) (fun y hy => hu y (by simp [hy])) x hx
      · exact hs x hx

end H89727
