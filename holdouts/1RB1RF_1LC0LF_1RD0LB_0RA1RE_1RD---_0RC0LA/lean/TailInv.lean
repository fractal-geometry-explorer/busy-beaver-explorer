import FarTail

set_option linter.unusedSimpArgs false

namespace U89727

def tU : List Grp := [(3, 2), (2, 1)]
/-- The tail: `k` units `3.2 2.1`, then the end `E` (`5.2 1.3` or `6.8 1.3`). -/
def tail (k : Nat) (E : List Grp) : List Grp := (List.replicate k tU).flatten ++ E

def RT : List (List Grp × List Grp) :=
  [([], [(5, 2), (1, 3)]),
   ([(4, 8), (3, 2), (3, 2)], [(5, 2), (1, 3)]),
   ([(3, 2), (4, 5), (3, 2), (6, 2), (3, 1), (3, 2), (3, 2)], [(5, 2), (1, 3)]),
   ([(2, 6), (2, 1), (3, 6), (3, 2), (4, 5), (3, 2), (6, 2), (3, 1), (3, 2), (3, 2)], [(5, 2), (1, 3)]),
   ([], [(6, 8), (1, 3)]),
   ([(3, 2), (2, 3), (3, 5), (2, 3), (2, 3)], [(6, 8), (1, 3)])]

def splitT (E l : List Grp) : Bool :=
  (List.range (l.length + 1)).any fun i => (l.take i).all inD2 && RT.contains (l.drop i, E)

/-- After a pass with no tail unit left: either the end `E` is still there, or the far part is one of `RF2`. -/
def splitT0 (E l : List Grp) : Bool :=
  (l.drop (l.length - 2) == E && splitT E (l.take (l.length - 2))) || splitOK l

def farOKT (S E : List Grp) : Bool :=
  DP2.all fun g =>
    if (g :: S).all isPass then
      splitT E ((g :: S).flatMap Rs ++ [(3, 5)]) &&
      match pass ⟨1, g :: S ++ E⟩ with
      | none => slotOK (S ++ E)
      | some f0 => f0.e == 3 && splitT0 E f0.gs
    else
      match pass ⟨1, g :: S⟩ with
      | none => false
      | some f0 => f0.e == 3 && splitT E f0.gs

def emptyS (e : Nat) (w S E : List Grp) : Bool :=
    if (w ++ S).all isPass then
      (let n := newEnd e ((w ++ S).flatMap Rs ++ [(3, 5)])
       decide (3 ≤ n.2.length) && R.contains (n.1, n.2.take 3) && splitT E (n.2.drop 3)) &&
      match pass ⟨e, w ++ S ++ E⟩ with
      | none => slotOK (S ++ E)
      | some f0 => R.contains (f0.e, f0.gs.take 3) && splitT0 E (f0.gs.drop 3)
    else
      match pass ⟨e, w ++ S⟩ with
      | none => false
      | some f0 => decide (3 ≤ f0.gs.length) && R.contains (f0.e, f0.gs.take 3) && splitT E (f0.gs.drop 3)

def emptyOKT (e : Nat) (w : List Grp) : Bool := !(w.all isPass) || RT.all fun p => emptyS e w p.1 p.2

theorem RT_ok : RT.all (fun p => farOKT p.1 p.2) = true := by decide +kernel

theorem R_empty_okT : R.all (fun s => emptyOKT s.1 s.2) = true := by decide +kernel

theorem tail_zero (E : List Grp) : tail 0 E = E := rfl

theorem tail_succ (k : Nat) (E : List Grp) : tail (k + 1) E = (3, 2) :: (2, 1) :: tail k E := by
  simp [tail, tU, List.replicate_succ]

/-- The far part after a pass: again a tail state, or a far shape of `RF2`. -/
def FarRes (rest : List Grp) : Prop := (∃ S E k, (S, E) ∈ RT ∧ rest = S ++ tail k E) ∨ rest ∈ RF2

theorem splitT_spec (E l : List Grp) (h : splitT E l = true) :
    ∃ s S, l = s ++ S ∧ (∀ x ∈ s, inD2 x = true) ∧ (S, E) ∈ RT := by
  simp only [splitT, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨i, -, hs, hf⟩ := h
  exact ⟨l.take i, l.drop i, (List.take_append_drop i l).symm, hs, hf⟩

theorem splitT_tail (E l : List Grp) (h : splitT E l = true) (k : Nat) :
    ∃ s rest, l ++ tail k E = s ++ rest ∧ (∀ x ∈ s, inD2 x = true) ∧ FarRes rest := by
  obtain ⟨s, S, rfl, hs, hS⟩ := splitT_spec E l h
  exact ⟨s, S ++ tail k E, by simp, hs, Or.inl ⟨S, E, k, hS, rfl⟩⟩

theorem splitT0_spec (E l : List Grp) (h : splitT0 E l = true) :
    ∃ s rest, l = s ++ rest ∧ (∀ x ∈ s, inD2 x = true) ∧ FarRes rest := by
  simp only [splitT0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · obtain ⟨s, rest, he, hs, hr⟩ := splitT_tail E _ h2 0
    refine ⟨s, rest, ?_, hs, hr⟩
    rw [← he, tail_zero, ← h1, List.take_append_drop]
  · obtain ⟨s, fw, he, hs, hf⟩ := splitOK_spec l h
    exact ⟨s, fw, he, hs, Or.inr hf⟩

theorem not_all_pass (l : List Grp) (h : l.all isPass = false) : ∃ x ∈ l, isPass x = false := by
  simpa using h

/-- The carry passes the window and deep part and meets the tail state `S` behind the deep group `g`. -/
theorem tail_far_step (f f' : Frame) (u0 S E : List Grp) (k : Nat) (g : Grp) (he : f.e ≠ 0)
    (hgs : f.gs = u0 ++ g :: (S ++ tail k E)) (hu : ∀ x ∈ u0, isPass x = true) (hDg : inD2 g = true)
    (hg : isPass g = true) (hS : (S, E) ∈ RT) (h : pass f = some f') :
    f'.e = eNext f.e ∧ ∃ s rest, f'.gs = front f.e ++ u0.flatMap Rs ++ s ++ rest ∧ (∀ x ∈ s, inD2 x = true) ∧
      FarRes rest := by
  obtain ⟨e, gs⟩ := f
  simp only at hgs he ⊢
  subst hgs
  rw [pass_prefix e he u0 _ g hu hg] at h
  have hok : farOKT S E = true := List.all_eq_true.mp RT_ok (S, E) hS
  unfold farOKT at hok
  have hgS := List.all_eq_true.mp hok g (DP2_of g hDg hg)
  -- the pass on the far part alone
  suffices H : ∃ f0, pass ⟨1, g :: (S ++ tail k E)⟩ = some f0 ∧ f0.e = 3 ∧
      ∃ s rest, f0.gs = s ++ rest ∧ (∀ x ∈ s, inD2 x = true) ∧ FarRes rest by
    obtain ⟨f0, hp, _, s, rest, hf0, hs, hr⟩ := H
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨rfl, s, rest, by simp [hf0], hs, hr⟩
  by_cases hall : (g :: S).all isPass = true
  · rw [if_pos hall] at hgS
    simp only [Bool.and_eq_true] at hgS
    obtain ⟨hk1, hk0⟩ := hgS
    cases k with
    | zero =>
      rw [tail_zero]
      have e1 : g :: (S ++ E) = g :: S ++ E := rfl
      rw [e1]
      cases hp : pass ⟨1, g :: S ++ E⟩ with
      | none =>
        rw [tail_zero, e1, hp] at h
        simp at h
      | some f0 =>
        rw [hp] at hk0
        simp only [Bool.and_eq_true, beq_iff_eq] at hk0
        exact ⟨f0, rfl, hk0.1, splitT0_spec E _ hk0.2⟩
    | succ k =>
      rw [tail_succ]
      have e1 : g :: (S ++ (3, 2) :: (2, 1) :: tail k E) = (g :: S) ++ (3, 2) :: (2, 1) :: tail k E := rfl
      rw [e1, pass_eat 1 (by omega) (g :: S) (tail k E) (List.all_eq_true.mp hall)]
      obtain ⟨s, rest, hsr, hs, hr⟩ := splitT_tail E _ hk1 k
      refine ⟨_, rfl, by simp [newEnd], s, rest, ?_, hs, hr⟩
      simp only [newEnd, if_pos rfl]
      rw [← hsr]; simp
  · have hall' : (g :: S).all isPass = false := by simpa using hall
    rw [if_neg hall] at hgS
    have e1 : g :: (S ++ tail k E) = (g :: S) ++ tail k E := rfl
    rw [e1, pass_append 1 (g :: S) (tail k E) (not_all_pass _ hall')]
    cases hp : pass ⟨1, g :: S⟩ with
    | none => rw [hp] at hgS; simp at hgS
    | some f0 =>
      rw [hp] at hgS
      simp only [Bool.and_eq_true, beq_iff_eq] at hgS
      obtain ⟨s, rest, hsr, hs, hr⟩ := splitT_tail E _ hgS.2 k
      exact ⟨_, rfl, hgS.1, s, rest, hsr, hs, hr⟩

theorem tail_far_overflow (f : Frame) (u0 S E : List Grp) (k : Nat) (g : Grp) (he : f.e ≠ 0)
    (hgs : f.gs = u0 ++ g :: (S ++ tail k E)) (hu : ∀ x ∈ u0, isPass x = true) (hDg : inD2 g = true)
    (hg : isPass g = true) (hS : (S, E) ∈ RT) (h : pass f = none) : k = 0 ∧ slotOK (S ++ E) = true := by
  obtain ⟨e, gs⟩ := f
  simp only at hgs he
  subst hgs
  rw [pass_prefix e he u0 _ g hu hg] at h
  have hok : farOKT S E = true := List.all_eq_true.mp RT_ok (S, E) hS
  unfold farOKT at hok
  have hgS := List.all_eq_true.mp hok g (DP2_of g hDg hg)
  by_cases hall : (g :: S).all isPass = true
  · rw [if_pos hall] at hgS
    simp only [Bool.and_eq_true] at hgS
    cases k with
    | zero =>
      refine ⟨rfl, ?_⟩
      have e1 : g :: (S ++ tail 0 E) = g :: S ++ E := rfl
      rw [e1] at h
      cases hp : pass ⟨1, g :: S ++ E⟩ with
      | none => have := hgS.2; rw [hp] at this; exact this
      | some f0 => rw [hp] at h; simp at h
    | succ k =>
      have e1 : g :: (S ++ tail (k + 1) E) = (g :: S) ++ (3, 2) :: (2, 1) :: tail k E := by rw [tail_succ]; rfl
      rw [e1, pass_eat 1 (by omega) (g :: S) (tail k E) (List.all_eq_true.mp hall)] at h
      simp at h
  · have hall' : (g :: S).all isPass = false := by simpa using hall
    rw [if_neg hall] at hgS
    have e1 : g :: (S ++ tail k E) = (g :: S) ++ tail k E := rfl
    rw [e1, pass_append 1 (g :: S) (tail k E) (not_all_pass _ hall')] at h
    cases hp : pass ⟨1, g :: S⟩ with
    | none => rw [hp] at hgS; simp at hgS
    | some f0 => rw [hp] at h; simp at h

theorem newEnd_append (e : Nat) (X T : List Grp) : newEnd e (X ++ T) = ((newEnd e X).1, (newEnd e X).2 ++ T) := by
  unfold newEnd; split <;> simp

/-- The window sits right on the tail state (no deep part). -/
theorem tail_empty_step (f f' : Frame) (w S E : List Grp) (k : Nat) (hR : (f.e, w) ∈ R)
    (hgs : f.gs = w ++ (S ++ tail k E)) (hw : ∀ x ∈ w, isPass x = true) (hS : (S, E) ∈ RT) (h : pass f = some f') :
    ∃ w' d' rest, (f'.e, w') ∈ R ∧ f'.gs = w' ++ d' ++ rest ∧ (∀ x ∈ d', inD2 x = true) ∧ FarRes rest := by
  have hok : emptyOKT f.e w = true := (List.all_eq_true.mp R_empty_okT) _ hR
  have he : f.e ≠ 0 := by
    intro h0; unfold pass at h; simp [h0] at h
  obtain ⟨e, gs⟩ := f
  simp only at hgs hok he hR ⊢
  subst hgs
  have hwall : w.all isPass = true := List.all_eq_true.mpr hw
  simp only [emptyOKT, hwall, Bool.not_true, Bool.false_or, List.all_eq_true] at hok
  have hS' := hok (S, E) hS
  unfold emptyS at hS'
  by_cases hall : (w ++ S).all isPass = true
  · rw [if_pos hall] at hS'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hS'
    obtain ⟨⟨⟨hlen, hRn⟩, hsp⟩, hk0⟩ := hS'
    cases k with
    | zero =>
      have e1 : w ++ (S ++ tail 0 E) = w ++ S ++ E := by simp [tail_zero]
      rw [e1] at h
      rw [h] at hk0
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hk0
      obtain ⟨s, rest, hsr, hs, hr⟩ := splitT0_spec E _ hk0.2
      refine ⟨f'.gs.take 3, s, rest, hk0.1, ?_, hs, hr⟩
      rw [List.append_assoc, ← hsr, List.take_append_drop]
    | succ k =>
      have e1 : w ++ (S ++ tail (k + 1) E) = (w ++ S) ++ (3, 2) :: (2, 1) :: tail k E := by rw [tail_succ]; simp
      rw [e1, pass_eat e he (w ++ S) (tail k E) (List.all_eq_true.mp hall), newEnd_append] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨s, rest, hsr, hs, hr⟩ := splitT_tail E _ hsp k
      refine ⟨_, s, rest, hRn, ?_, hs, hr⟩
      simp only
      rw [List.append_assoc, ← hsr, ← List.append_assoc, List.take_append_drop]
  · have hall' : (w ++ S).all isPass = false := by simpa using hall
    rw [if_neg hall] at hS'
    have e1 : w ++ (S ++ tail k E) = (w ++ S) ++ tail k E := by simp
    rw [e1, pass_append e (w ++ S) (tail k E) (not_all_pass _ hall')] at h
    cases hp : pass ⟨e, w ++ S⟩ with
    | none => rw [hp] at h; simp at h
    | some f0 =>
      rw [hp] at h hS'
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hS'
      obtain ⟨⟨hlen, hRn⟩, hsp⟩ := hS'
      obtain ⟨s, rest, hsr, hs, hr⟩ := splitT_tail E _ hsp k
      refine ⟨f0.gs.take 3, s, rest, ?_, ?_, hs, hr⟩
      · simpa using hRn
      · simp only
        rw [List.append_assoc, ← hsr, ← List.append_assoc, List.take_append_drop]

theorem tail_empty_overflow (f : Frame) (w S E : List Grp) (k : Nat) (hR : (f.e, w) ∈ R)
    (hgs : f.gs = w ++ (S ++ tail k E)) (hw : ∀ x ∈ w, isPass x = true) (hS : (S, E) ∈ RT) (he : f.e ≠ 0)
    (h : pass f = none) : k = 0 ∧ slotOK (S ++ E) = true := by
  have hok : emptyOKT f.e w = true := (List.all_eq_true.mp R_empty_okT) _ hR
  obtain ⟨e, gs⟩ := f
  simp only at hgs hok he
  subst hgs
  have hwall : w.all isPass = true := List.all_eq_true.mpr hw
  simp only [emptyOKT, hwall, Bool.not_true, Bool.false_or, List.all_eq_true] at hok
  have hS' := hok (S, E) hS
  unfold emptyS at hS'
  by_cases hall : (w ++ S).all isPass = true
  · rw [if_pos hall] at hS'
    simp only [Bool.and_eq_true] at hS'
    cases k with
    | zero =>
      refine ⟨rfl, ?_⟩
      have e1 : w ++ (S ++ tail 0 E) = w ++ S ++ E := by simp [tail_zero]
      rw [e1] at h
      have := hS'.2; rw [h] at this; exact this
    | succ k =>
      have e1 : w ++ (S ++ tail (k + 1) E) = (w ++ S) ++ (3, 2) :: (2, 1) :: tail k E := by rw [tail_succ]; simp
      rw [e1, pass_eat e he (w ++ S) (tail k E) (List.all_eq_true.mp hall)] at h
      simp at h
  · have hall' : (w ++ S).all isPass = false := by simpa using hall
    rw [if_neg hall] at hS'
    have e1 : w ++ (S ++ tail k E) = (w ++ S) ++ tail k E := by simp
    rw [e1, pass_append e (w ++ S) (tail k E) (not_all_pass _ hall')] at h
    cases hp : pass ⟨e, w ++ S⟩ with
    | none => rw [hp] at hS'; simp at hS'
    | some f0 => rw [hp] at h; simp at h

/-- The tail invariant: window of `R`, deep part in `Dset2` (possibly empty), then a tail state of `RT` and `k`
units and the end. -/
def TInv (f : Frame) : Prop :=
  ∃ w d S E k, (f.e, w) ∈ R ∧ f.gs = w ++ d ++ (S ++ tail k E) ∧ (∀ x ∈ d, inD2 x = true) ∧ (S, E) ∈ RT

theorem TInv_of_res (e : Nat) (w d rest : List Grp) (gs : List Grp) (hR : (e, w) ∈ R) (hgs : gs = w ++ d ++ rest)
    (hd : ∀ x ∈ d, inD2 x = true) (hr : FarRes rest) : TInv ⟨e, gs⟩ ∨ Inv2 ⟨e, gs⟩ := by
  rcases hr with ⟨S, E, k, hS, rfl⟩ | hf
  · exact Or.inl ⟨w, d, S, E, k, hR, hgs, hd, hS⟩
  · exact Or.inr ⟨w, d, rest, hR, hgs, hd, hf⟩

theorem step_tail (f f' : Frame) (hf : TInv f) (h : pass f = some f') : TInv f' ∨ Inv2 f' := by
  obtain ⟨w, d, S, E, k, hR, hgs, hd, hS⟩ := hf
  by_cases hstop : ∃ x ∈ w ++ d, isPass x = false
  · obtain ⟨w', d', h1, h2, h3⟩ := near_inv2 f f' w d (S ++ tail k E) hR hgs hd hstop h
    exact Or.inl ⟨w', d', S, E, k, h1, h2, h3, hS⟩
  · have hall : ∀ x ∈ w ++ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    by_cases hdne : d = []
    · subst hdne
      obtain ⟨w', d', rest, h1, h2, h3, h4⟩ := tail_empty_step f f' w S E k hR (by simpa using hgs)
        (fun x hx => hall x (by simp [hx])) hS h
      obtain ⟨e', gs'⟩ := f'
      exact TInv_of_res e' w' d' rest gs' h1 h2 h3 h4
    · have hok : winOK2 f.e w = true := (List.all_eq_true.mp R_ok2) _ hR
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
      have hgs' : f.gs = (w ++ d0) ++ g :: (S ++ tail k E) := by rw [hgs]; simp
      have hu : ∀ x ∈ w ++ d0, isPass x = true := fun x hx => hall x (by simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx])
      obtain ⟨he', s, rest, hgs'', hs, hr⟩ :=
        tail_far_step f f' (w ++ d0) S E k g he hgs' hu (hd g (by simp)) (hall g (by simp)) hS h
      obtain ⟨e', gs'⟩ := f'
      simp only at he' hgs''
      refine TInv_of_res e' ((front f.e ++ w.flatMap Rs).take 3)
        ((front f.e ++ w.flatMap Rs).drop 3 ++ d0.flatMap Rs ++ s) rest gs' (by rw [he']; exact hA1) ?_ ?_ hr
      · rw [hgs'']; simp only [List.flatMap_append, ← List.append_assoc, List.take_append_drop]
      · intro x hx; simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hA1d x hx
        · exact flatMap_Rs_D2 d0 (fun y hy => hd y (by simp [hy])) (fun y hy => hu y (by simp [hy])) x hx
        · exact hs x hx

/-- An overflow from the tail invariant: no unit is left and the slot is 2.5 or 2.6. -/
theorem overflow_tail (f : Frame) (hf : TInv f) (h : pass f = none) :
    ∃ w d S E, (f.e, w) ∈ R ∧ f.gs = w ++ d ++ (S ++ E) ∧ (∀ x ∈ d, inD2 x = true) ∧ slotOK (S ++ E) = true := by
  obtain ⟨w, d, S, E, k, hR, hgs, hd, hS⟩ := hf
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
    exact pass_some_of_stop2 e he (w ++ d) _ hl hstop h
  · have hall : ∀ x ∈ w ++ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    by_cases hdne : d = []
    · subst hdne
      obtain ⟨rfl, hsl⟩ := tail_empty_overflow f w S E k hR (by simpa using hgs) (fun x hx => hall x (by simp [hx])) hS he h
      exact ⟨w, [], S, E, hR, by simpa [tail_zero] using hgs, by simp, hsl⟩
    · obtain ⟨d0, g, rfl⟩ : ∃ d0 g, d = d0 ++ [g] := by
        rcases List.eq_nil_or_concat d with h0 | ⟨L, b, hL⟩
        · exact absurd h0 hdne
        · exact ⟨L, b, by rw [hL, List.concat_eq_append]⟩
      have hgs' : f.gs = (w ++ d0) ++ g :: (S ++ tail k E) := by rw [hgs]; simp
      obtain ⟨rfl, hsl⟩ := tail_far_overflow f (w ++ d0) S E k g he hgs'
        (fun x hx => hall x (by simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx <;> simp [hx]))
        (hd g (by simp)) (hall g (by simp)) hS h
      exact ⟨w, d0 ++ [g], S, E, hR, by simpa [tail_zero] using hgs, hd, hsl⟩

/-- An overflow frame with slot 2.5 or 2.6. -/
def OvOK (f : Frame) : Prop :=
  ∃ w d fw, (f.e, w) ∈ R ∧ f.gs = w ++ d ++ fw ∧ (∀ x ∈ d, inD2 x = true) ∧ slotOK fw = true

theorem ovOK_of (f : Frame) (hf : TInv f ∨ Inv2 f) (h : pass f = none) : OvOK f := by
  rcases hf with hf | hf
  · obtain ⟨w, d, S, E, hR, hgs, hd, hsl⟩ := overflow_tail f hf h
    exact ⟨w, d, S ++ E, hR, hgs, hd, hsl⟩
  · obtain ⟨w, d, fw, hR, hgs, hd, hfw⟩ := hf
    exact ⟨w, d, fw, hR, hgs, hd, inv_overflow2 f w d fw hR hgs hd hfw h⟩

theorem step_TI (f f' : Frame) (hf : TInv f ∨ Inv2 f) (h : pass f = some f') : TInv f' ∨ Inv2 f' := by
  rcases hf with hf | hf
  · exact step_tail f f' hf h
  · obtain ⟨w, d, fw, hR, hgs, hd, hfw⟩ := hf
    exact Or.inr (inv_step2 f f' w d fw hR hgs hd hfw h)

/-- From a frame of the tail invariant or the widened far invariant, for any number j of passes: either all are
defined and the frame is again in one of the two, or an earlier pass is an overflow with slot 2.5 or 2.6. -/
theorem tail_iter (f : Frame) (hf : TInv f ∨ Inv2 f) (j : Nat) :
    (∃ f', passIter j f = some f' ∧ (TInv f' ∨ Inv2 f')) ∨
    (∃ i < j, ∃ f', passIter i f = some f' ∧ pass f' = none ∧ OvOK f') := by
  induction j generalizing f with
  | zero => exact Or.inl ⟨f, rfl, hf⟩
  | succ j ih =>
    cases hp : pass f with
    | none => exact Or.inr ⟨0, by omega, f, rfl, hp, ovOK_of f hf hp⟩
    | some f1 =>
      rcases ih f1 (step_TI f f1 hf hp) with ⟨f', h', hf'⟩ | ⟨i, hi, f', h', rest⟩
      · exact Or.inl ⟨f', by simp [passIter, hp, h'], hf'⟩
      · exact Or.inr ⟨i + 1, by omega, f', by simp [passIter, hp, h'], rest⟩

/-! ## The known epoch starts reach the two invariants

`fitXF gs`: after dropping at most three near groups, the groups are a deep part in `Dset2` followed by a tail state
and its tail, or by a far shape of `RF2`. -/

def tEnds : List (List Grp) := [[(5, 2), (1, 3)], [(6, 8), (1, 3)]]

/-- `l` is `X ++ (3.2 2.1)^k` with `splitT E X`, for some `k ≤ n`. -/
def stripFit (E : List Grp) : Nat → List Grp → Bool
  | 0, l => splitT E l
  | n + 1, l => splitT E l || (l.drop (l.length - 2) == tU && stripFit E n (l.take (l.length - 2)))

def tailFit (l : List Grp) : Bool :=
  splitOK l || tEnds.any fun E => l.drop (l.length - 2) == E && stripFit E l.length (l.take (l.length - 2))

def fitXF (gs : List Grp) : Bool := (List.range 4).any fun j => tailFit (gs.drop j)

theorem stripFit_spec (E : List Grp) : ∀ (n : Nat) (l : List Grp), stripFit E n l = true →
    ∃ X k, l = X ++ (List.replicate k tU).flatten ∧ splitT E X = true
  | 0, l, h => ⟨l, 0, by simp, h⟩
  | n + 1, l, h => by
    simp only [stripFit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨l, 0, by simp, h⟩
    · obtain ⟨X, k, hX, hs⟩ := stripFit_spec E n _ h2
      refine ⟨X, k + 1, ?_, hs⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc, ← hX, ← h1,
        List.take_append_drop]

theorem tailFit_spec (l : List Grp) (h : tailFit l = true) :
    ∃ d rest, l = d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest := by
  simp only [tailFit, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨E, hE, h1, h2⟩
  · obtain ⟨d, fw, he, hd, hf⟩ := splitOK_spec l h
    exact ⟨d, fw, he, hd, Or.inr hf⟩
  · obtain ⟨X, k, hX, hs⟩ := stripFit_spec E _ _ h2
    obtain ⟨d, S, rfl, hd, hS⟩ := splitT_spec E X hs
    refine ⟨d, S ++ tail k E, ?_, hd, Or.inl ⟨S, E, k, hS, rfl⟩⟩
    rw [← List.take_append_drop (l.length - 2) l, hX, h1]
    simp [tail]

theorem fitXF_spec (gs : List Grp) (h : fitXF gs = true) :
    ∃ j ≤ 3, ∃ d rest, gs = gs.take j ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest := by
  simp only [fitXF, List.any_eq_true, List.mem_range] at h
  obtain ⟨j, hj, h⟩ := h
  obtain ⟨d, rest, he, hd, hr⟩ := tailFit_spec _ h
  exact ⟨j, by omega, d, rest, by rw [List.append_assoc, ← he, List.take_append_drop], hd, hr⟩

theorem window_fit (n : Nat) (w : List Bool) (h : (tIter n ⟨[], w⟩).map (fun f => fitXF f.gs) = some true)
    (r : List Bool) : ∃ f, sIter n ⟨[], w ++ r⟩ = some f ∧
      ∃ j ≤ 3, ∃ d rest, f.gs = f.gs.take j ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest := by
  obtain ⟨f, hf, hF⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, tIter_window n [] w r f hf, fitXF_spec _ hF⟩

/-- The first 75 old top groups (farthest first) at start A's overflow at pass 11,853. -/
def oldA3 : List Grp := [(2, 5), (2, 3), (3, 5), (3, 3), (2, 2), (2, 3), (4, 3), (2, 3), (2, 2), (2, 2), (4, 3), (2, 2), (2, 2), (2, 3), (2, 2), (2, 2), (2, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 3), (2, 2), (2, 2), (4, 3), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 5), (2, 3), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2)]

/-- The first 45 old top groups at start E's overflow at pass 2,210. -/
def oldE3 : List Grp := [(2, 6), (3, 5), (3, 5), (2, 2), (4, 3), (2, 2), (2, 5), (2, 3), (2, 2), (2, 2), (2, 2), (4, 3), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2)]

theorem epA3_fit_c : (tIter 66 ⟨[], epWin oldA3⟩).map (fun f => fitXF f.gs) = some true := by decide +kernel
theorem epA4_fit_c : (tIter 32 ⟨[], epWin oldA4⟩).map (fun f => fitXF f.gs) = some true := by decide +kernel
theorem epE3_fit_c : (tIter 38 ⟨[], epWin oldE3⟩).map (fun f => fitXF f.gs) = some true := by decide +kernel
theorem epE4_fit_c : (tIter 20 ⟨[], epWin oldE4⟩).map (fun f => fitXF f.gs) = some true := by decide +kernel

/-- At the four later epoch starts, whatever lies deeper in the old tape, after 66, 32, 38 and 20 passes the groups
are at most three near groups, a deep part in `Dset2`, and a far part of the tail invariant or of `RF2`. -/
theorem ep_fit (r : List Bool) :
    (∃ f, sIter 66 ⟨[], epWin oldA3 ++ r⟩ = some f ∧
      ∃ j ≤ 3, ∃ d rest, f.gs = f.gs.take j ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest) ∧
    (∃ f, sIter 32 ⟨[], epWin oldA4 ++ r⟩ = some f ∧
      ∃ j ≤ 3, ∃ d rest, f.gs = f.gs.take j ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest) ∧
    (∃ f, sIter 38 ⟨[], epWin oldE3 ++ r⟩ = some f ∧
      ∃ j ≤ 3, ∃ d rest, f.gs = f.gs.take j ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest) ∧
    (∃ f, sIter 20 ⟨[], epWin oldE4 ++ r⟩ = some f ∧
      ∃ j ≤ 3, ∃ d rest, f.gs = f.gs.take j ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest) :=
  ⟨window_fit _ _ epA3_fit_c r, window_fit _ _ epA4_fit_c r, window_fit _ _ epE3_fit_c r, window_fit _ _ epE4_fit_c r⟩

end U89727
