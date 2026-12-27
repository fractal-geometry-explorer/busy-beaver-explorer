import TailInv

/-!
# The far end while the old tape is read

`FarEnd2.lean` and `TailInv.lean` are stated for passes on a blank tape (`pass` on `Frame`). During an epoch the
passes read the old tape (`spass` on `XF`): the carry runs over the groups exactly as in `pass` (`core`), and the end
move then puts the groups read from the old tape in front (`scanC`, `scanE`). Here: when the groups are a deep part in
`Dset2` and a far part of the tail invariant or of `RF2` (`FarRes`), an old-tape pass leaves the new groups it read in
front of again such a deep part and far part (`xf_step`); when the pass is not defined by the token end moves, the far
part has slot 2.5 or 2.6 (`xf_overflow`). What is left open is that the groups read from the old tape lie in `Dset2`.
-/

set_option linter.unusedSimpArgs false

namespace U89727

theorem mem_takeWhile_p {p : Grp → Bool} : ∀ (d : List Grp) (x : Grp), x ∈ d.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: d, x, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile_p d x h
    · simp [List.takeWhile_cons, hy] at h

theorem dropWhile_head_p {p : Grp → Bool} : ∀ (d : List Grp) (t : Grp) (r : List Grp),
    d.dropWhile p = t :: r → p t = false
  | [], _, _, h => by simp at h
  | y :: d, t, r, h => by
    by_cases hy : p y = true
    · simp only [List.dropWhile_cons, hy, ite_true] at h
      exact dropWhile_head_p d t r h
    · have hy' : p y = false := by simpa using hy
      simp only [List.dropWhile_cons, hy', ite_false, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact hy'

theorem core_pass1 (gs L : List Grp) (h : core gs = some L) : pass ⟨1, gs⟩ = some ⟨3, L⟩ := by
  unfold core at h
  unfold pass
  simp only [show (1 : Nat) ≠ 0 by omega, ite_false]
  cases ht : turn (gs.dropWhile isPass) with
  | none => simp [ht] at h
  | some v =>
    rcases v with out | ⟨P, r⟩
    · simp only [ht, Option.some.injEq] at h ⊢
      subst h; simp [newEnd]
    · simp only [ht] at h ⊢
      cases hs : splitLast (gs.takeWhile isPass) with
      | none => simp [hs] at h
      | some ag =>
        obtain ⟨a, g⟩ := ag
        simp only [hs, Option.some.injEq] at h ⊢
        subst h; simp [newEnd]

/-- The carry over a deep part in `Dset2` and a far part of `FarRes`, as far as `core` goes. -/
theorem core_far (d rest L : List Grp) (hd : ∀ x ∈ d, inD2 x = true) (hdne : d ≠ []) (hr : FarRes rest)
    (hc : core (d ++ rest) = some L) : ∃ d' rest', L = d' ++ rest' ∧ (∀ x ∈ d', inD2 x = true) ∧ FarRes rest' := by
  by_cases hstop : ∃ x ∈ d, isPass x = false
  · -- the carry turns inside the deep part
    obtain ⟨d1, t, r', hdeq, hd1, ht⟩ : ∃ d1 t r', d = d1 ++ t :: r' ∧ (∀ x ∈ d1, isPass x = true) ∧
        isPass t = false := by
      have hne := dropWhile_ne_nil d hstop
      obtain ⟨t, r', hdr⟩ : ∃ t r', d.dropWhile isPass = t :: r' := by
        cases h' : d.dropWhile isPass with
        | nil => exact absurd h' hne
        | cons t r' => exact ⟨t, r', rfl⟩
      refine ⟨d.takeWhile isPass, t, r', ?_, fun x hx => mem_takeWhile_p d x hx, dropWhile_head_p d t r' hdr⟩
      rw [← hdr, List.takeWhile_append_dropWhile]
    subst hdeq
    have hDt : inD2 t = true := hd t (by simp)
    have hDr' : ∀ x ∈ r', inD2 x = true := fun x hx => hd x (by simp [hx])
    have hDd1 : ∀ x ∈ d1, inD2 x = true := fun x hx => hd x (by simp [hx])
    by_cases hd10 : d1 = []
    · subst hd10
      simp only [List.nil_append, List.cons_append] at hc
      unfold core at hc
      have hT : (t :: (r' ++ rest)).takeWhile isPass = [] := by simp [List.takeWhile_cons, ht]
      have hD : (t :: (r' ++ rest)).dropWhile isPass = t :: (r' ++ rest) := by simp [List.dropWhile_cons, ht]
      simp only [hT, hD] at hc
      rcases D2_nonpass t hDt ht with rfl | rfl | rfl | rfl
      · simp [turn, splitLast] at hc
      · simp [turn] at hc; subst hc
        exact ⟨[(4, 3)] ++ r', rest, by simp, by
          intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | hx; · decide
          · exact hDr' x hx, hr⟩
      · simp [turn] at hc; subst hc
        exact ⟨[(2, 1), (4, 3)] ++ r', rest, by simp, by
          intro x hx; simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil] at hx
          rcases hx with (rfl | rfl | h0) | hx
          · decide
          · decide
          · exact absurd h0 (by simp)
          · exact hDr' x hx, hr⟩
      · simp [turn] at hc; subst hc
        exact ⟨[(3, 3)] ++ r', rest, by simp, by
          intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | hx; · decide
          · exact hDr' x hx, hr⟩
    · have hp := core_pass1 _ _ hc
      have e1 : d1 ++ t :: r' ++ rest = d1 ++ ([] ++ t :: (r' ++ rest)) := by simp
      rw [e1] at hp
      obtain ⟨-, B, hB, hL⟩ := pass_deep2 1 (by omega) d1 [] (r' ++ rest) t hd10 hd1 (by simp) ht hDt (by simp) _ hp
      simp only [front, ite_true, List.nil_append] at hL
      rcases hL with hL | hL
      · refine ⟨d1.flatMap Rs ++ B ++ r', rest, by simp [hL], ?_, hr⟩
        intro x hx; simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact flatMap_Rs_D2 d1 hDd1 hd1 x hx
        · exact hB x hx
        · exact hDr' x hx
      · refine ⟨d1.dropLast.flatMap Rs ++ MRs (d1.getLastD (0, 0)) 3 ++ B ++ r', rest, by simp [hL], ?_, hr⟩
        have hl : d1.getLastD (0, 0) ∈ d1 := by
          rw [List.getLastD_eq_getLast?]; cases h' : d1.getLast? with
          | none => simp at h'; exact absurd h' hd10
          | some g => simp [List.mem_of_getLast? h']
        intro x hx; simp only [List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact flatMap_Rs_D2 _ (fun y hy => hDd1 y (List.dropLast_subset _ hy))
            (fun y hy => hd1 y (List.dropLast_subset _ hy)) x hx
        · exact MRs_D2 _ (hDd1 _ hl) (hd1 _ hl) x hx
        · exact hB x hx
        · exact hDr' x hx
  · -- the carry passes the deep part and meets the far part behind its last group
    have hall : ∀ x ∈ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    obtain ⟨u0, g, rfl⟩ : ∃ u0 g, d = u0 ++ [g] := by
      rcases List.eq_nil_or_concat d with h0 | ⟨L', b, hL⟩
      · exact absurd h0 hdne
      · exact ⟨L', b, by rw [hL, List.concat_eq_append]⟩
    have hu : ∀ x ∈ u0, isPass x = true := fun x hx => hall x (by simp [hx])
    have hDu : ∀ x ∈ u0, inD2 x = true := fun x hx => hd x (by simp [hx])
    have hp := core_pass1 _ _ hc
    rcases hr with ⟨S, E, k, hS, rfl⟩ | hf
    · obtain ⟨-, s, rest', hL, hs, hr'⟩ := tail_far_step ⟨1, u0 ++ [g] ++ (S ++ tail k E)⟩ ⟨3, L⟩ u0 S E k g
        (by simp) (by simp) hu (hd g (by simp)) (hall g (by simp)) hS hp
      refine ⟨u0.flatMap Rs ++ s, rest', by simpa [front] using hL, ?_, hr'⟩
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact flatMap_Rs_D2 u0 hDu hu x hx
      · exact hs x hx
    · obtain ⟨-, s, fw', hL, hs, hf'⟩ := far_step2 ⟨1, u0 ++ [g] ++ rest⟩ ⟨3, L⟩ u0 rest g
        (by simp) (by simp) hu (hd g (by simp)) (hall g (by simp)) hf hp
      refine ⟨u0.flatMap Rs ++ s, fw', by simpa [front] using hL, ?_, Or.inr hf'⟩
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact flatMap_Rs_D2 u0 hDu hu x hx
      · exact hs x hx

/-- The groups an end move reads from the old tape: after a C-turn (`scan 2 0`) or an E-turn at a deep `2.1`
(`scan 3 2`). -/
def ReadNew (y : List Bool) (N : List Grp) (y' : List Bool) : Prop :=
  ∃ t, pad y = false :: t ∧ (scan 2 0 [] t = some (N, y') ∨ scan 3 2 [] t = some (N, y'))

theorem scanC_eq (out : List Grp) (y : List Bool) (f' : XF) (h : scanC out y = some f') :
    ∃ N, f'.gs = N ++ out ∧ ReadNew y N f'.y := by
  unfold scanC at h
  split at h
  · rename_i t ht
    cases hs : scan 2 0 [] t with
    | none => simp [hs] at h
    | some x =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨x.1, rfl, t, ht, Or.inl (by simp [hs])⟩
  · simp at h

theorem scanE3_eq (r : List Grp) (y : List Bool) (f' : XF) (h : scanE 3 r y = some f') :
    ∃ N, f'.gs = N ++ r ∧ ReadNew y N f'.y := by
  unfold scanE at h
  simp only [show 1 ≤ 3 by omega, ite_true] at h
  split at h
  · rename_i t ht
    cases hs : scan 3 2 [] t with
    | none => simp [hs] at h
    | some x =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨x.1, rfl, t, ht, Or.inr (by simp [hs])⟩
  · simp at h

/-- One pass over the old tape, with a nonempty deep part in `Dset2` and a far part of `FarRes`: either the new groups
read from the old tape come in front of a deep part in `Dset2` and a far part of `FarRes`, or the pass overflows at
the far end (the whole deep part passes the carry and the far part has one group `1.q` behind its passing groups). -/
theorem xf_step (d rest : List Grp) (y : List Bool) (hd : ∀ x ∈ d, inD2 x = true) (hdne : d ≠ []) (hr : FarRes rest)
    (f' : XF) (h : spass ⟨d ++ rest, y⟩ = some f') :
    (∃ N d' rest', f'.gs = N ++ d' ++ rest' ∧ (∀ x ∈ d', inD2 x = true) ∧ FarRes rest' ∧ ReadNew y N f'.y) ∨
    ((∀ x ∈ d, isPass x = true) ∧ ∃ q, rest.dropWhile isPass = [(1, q)]) := by
  cases hc : core (d ++ rest) with
  | some out =>
    unfold spass at h
    simp only [hc] at h
    obtain ⟨N, hN, hR⟩ := scanC_eq out y f' h
    obtain ⟨d', rest', hout, hd', hr'⟩ := core_far d rest out hd hdne hr hc
    exact Or.inl ⟨N, d', rest', by rw [hN, hout, List.append_assoc], hd', hr', hR⟩
  | none =>
    by_cases hstop : ∃ x ∈ d, isPass x = false
    · left
      obtain ⟨d1, t, r', hdeq, hd1, ht⟩ : ∃ d1 t r', d = d1 ++ t :: r' ∧ (∀ x ∈ d1, isPass x = true) ∧
          isPass t = false := by
        have hne := dropWhile_ne_nil d hstop
        obtain ⟨t, r', hdr⟩ : ∃ t r', d.dropWhile isPass = t :: r' := by
          cases h' : d.dropWhile isPass with
          | nil => exact absurd h' hne
          | cons t r' => exact ⟨t, r', rfl⟩
        refine ⟨d.takeWhile isPass, t, r', ?_, fun x hx => mem_takeWhile_p d x hx, dropWhile_head_p d t r' hdr⟩
        rw [← hdr, List.takeWhile_append_dropWhile]
      subst hdeq
      have hDt : inD2 t = true := hd t (by simp)
      have hDr' : ∀ x ∈ r', inD2 x = true := fun x hx => hd x (by simp [hx])
      have hT : (d1 ++ t :: r' ++ rest).takeWhile isPass = d1 := by
        rw [List.append_assoc, List.takeWhile_append_of_pos hd1]; simp [List.takeWhile_cons, ht]
      have hD : (d1 ++ t :: r' ++ rest).dropWhile isPass = t :: (r' ++ rest) := by
        rw [List.append_assoc, List.dropWhile_append_of_pos hd1]; simp [List.dropWhile_cons, ht]
      unfold core at hc
      simp only [hT, hD] at hc
      rcases D2_nonpass t hDt ht with rfl | rfl | rfl | rfl
      · cases hs : splitLast d1 with
        | some ag => obtain ⟨a, g⟩ := ag; simp [turn, hs] at hc
        | none =>
          have hd10 : d1 = [] := by
            cases d1 with
            | nil => rfl
            | cons x l => rw [splitLast_some_eq _ (by simp)] at hs; simp at hs
          subst hd10
          have hc' : core ([] ++ (2, 1) :: r' ++ rest) = none := by
            unfold core; simp only [hT, hD]; exact hc
          unfold spass at h
          simp only [hc', hT, hD] at h
          simp only [turn, show (2 ≤ 2 ∧ (1 : Nat) = 1) by omega, and_self, ite_true] at h
          obtain ⟨N, hN, hR⟩ := scanE3_eq _ y f' h
          exact ⟨N, r', rest, by rw [hN, List.append_assoc], hDr', hr, hR⟩
      · simp [turn] at hc
      · simp [turn] at hc
      · simp [turn] at hc
    · right
      have hall : ∀ x ∈ d, isPass x = true := by
        intro x hx; cases hpx : isPass x
        · exact absurd ⟨x, hx, hpx⟩ hstop
        · rfl
      refine ⟨hall, ?_⟩
      have hT : (d ++ rest).takeWhile isPass = d ++ rest.takeWhile isPass := List.takeWhile_append_of_pos hall
      have hD : (d ++ rest).dropWhile isPass = rest.dropWhile isPass := List.dropWhile_append_of_pos hall
      have hTne : d ++ rest.takeWhile isPass ≠ [] := by simp [hdne]
      obtain ⟨a, l, hal⟩ : ∃ a l, d ++ rest.takeWhile isPass = a :: l := by
        cases h' : d ++ rest.takeWhile isPass with
        | nil => exact absurd h' hTne
        | cons a l => exact ⟨a, l, rfl⟩
      unfold spass at h
      simp only [hc, hT, hD, hal] at h
      unfold xpass at h
      simp only [hc, hT, hD, hal] at h
      split at h <;> first
        | exact ⟨_, ‹List.dropWhile isPass rest = [(1, _)]›⟩
        | simp_all
