import ZoneSafeCore

/-!
# One step of the zone simulator keeps the checked invariant

`step_ok`: from a configuration of `Inv`, unless `stopC` holds, `astep` is not `stuck` and every next configuration
is in `Inv` again.  The obligations are those of `entryOK`, discharged with the window lemmas of `ZoneSafeCore`.
-/

namespace TM
namespace Zone
namespace Safe

section
variable {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {rr rl : List (Rule Q)} {K : Nat}
  {D S : List (Nat × Nat)} {s0 : Nat} {qn : Q → Nat} {A : SA} {T : NT (List (Key Q × List Nat))}
  {stopA : Key Q → Nat → Bool}

theorem lab_parts (x e s : Nat) (hx : x ≤ 2) (he : e ≤ 1) :
    (x + 3 * e + 6 * s) % 3 = x ∧ (x + 3 * e + 6 * s) / 3 % 2 = e ∧ (x + 3 * e + 6 * s) / 6 = s := by
  omega

theorem toNat_le (b : Bool) : b.toNat ≤ 2 := by cases b <;> decide

theorem ite_le (r : List Nat) : (if r.isEmpty then 1 else 0) ≤ 1 := by split <;> decide

theorem dec_toNat (b : Bool) : (decide (b.toNat = 1)) = b := by cases b <;> rfl

theorem dec_c3 (b : List Bool) : (decide (c3 b = 1)) = b.headD false := by
  cases b with
  | nil => rfl
  | cons x _ => cases x <;> rfl

theorem headD_toNat (a : List Bool) : (a.headD false).toNat = if c3 a = 2 then 0 else c3 a := by
  cases a with
  | nil => rfl
  | cons x _ => cases x <;> rfl

theorem labs_map_nil : labs S s0 ([] : List Nat) = [] := rfl

theorem srun_cons (x : Nat) (r : List Nat) : srun S s0 (x :: r) = dstep S (srun S s0 r) x := rfl

/-- The left zone. -/
theorem step_okL (hc : check δ rr rl K D S s0 qn A T stopA = true) (hK : 0 < K) (hD : tabOK D = true)
    {a b m o : List Bool} {q : Q} (hi : Inv K D S s0 qn A T ⟨.L, a, b, m, o, q⟩)
    (hs : stopC K D S s0 stopA ⟨.L, a, b, m, o, q⟩ = false) :
    astep δ rr rl ⟨.L, a, b, m, o, q⟩ ≠ .stuck ∧
      ∀ y, astep δ rr rl ⟨.L, a, b, m, o, q⟩ = .next y → Inv K D S s0 qn A T y := by
  obtain ⟨p, hp, hsl⟩ := hi
  have he := entry_of_check hc hp
  simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at he
  obtain ⟨he1, he2⟩ := he
  cases b with
  | nil =>
    have hbot : p ∈ A.bot := by
      simp only [stk, List.map_nil, labs] at hsl
      cases hsl with
      | nil h => exact h
    have hx : crossL rr K D S s0 qn A T (key K D ⟨.L, a, [], m, o, q⟩) = true := by
      simp [key] at he1
      exact he1.resolve_left (fun h => h hbot)
    simp only [crossL, key] at hx
    obtain ⟨rest, hr1, hr2⟩ := kcells_ok K a
    obtain ⟨hy, -⟩ := findA_ok (rs := rr) (q := q) (m := m) hr2
    cases hf : findA rr q m (kcells K (win K a)).1 (kcells K (win K a)).2 with
    | no => rw [hf] at hx; cases hx
    | unk => rw [hf] at hx; cases hx
    | yes r =>
      rw [hf] at hx
      have hfind := hy r hf
      rw [← hr1] at hfind
      simp only [astep, hfind]
      refine ⟨by simp, ?_⟩
      intro y hy'
      simp only [Res.next.injEq] at hy'
      subst hy'
      rw [List.all_eq_true] at hx
      obtain ⟨p2, hp2, hacc⟩ := anyK_inv (hx _ (popsD_ok hK hD r.u.length a))
      exact ⟨p2, hp2, SL.of_accepts hacc⟩
  | cons x b' =>
    simp only [stk, List.map_cons, labs] at hsl
    cases hsl with
    | cons hed hsl' =>
    rename_i p'
    have hstep := he2 _ hed
    simp only [key, Bool.false_eq_true, ite_false] at hstep
    obtain ⟨l1, l2, l3⟩ := lab_parts x.toNat _ (srun S s0 (b'.map Bool.toNat)) (toNat_le x) (ite_le (b'.map Bool.toNat))
    have hstop : stopA ⟨false, q, m, win K a, drun D (a.drop K), c3 o, win K o.tail, 0⟩
        (x.toNat + 3 * (if (b'.map Bool.toNat).isEmpty then 1 else 0) + 6 * srun S s0 (b'.map Bool.toNat)) = false := by
      simpa [stopC, stk, labs, key] using hs
    simp only [stepL, hstop, Bool.false_or, l1, dec_toNat] at hstep
    simp only [astep]
    cases hd : δ q x with
    | none => simp
    | some t =>
      obtain ⟨w, d, q2⟩ := t
      rw [hd] at hstep
      cases d with
      | R =>
        refine ⟨by simp, ?_⟩
        intro y hy'
        simp only [Res.next.injEq] at hy'
        subst hy'
        obtain ⟨p2, hp2, hsub⟩ := anyK_inv hstep
        refine ⟨p2, ?_, SL.of_sub hsub hsl'⟩
        simpa [key, ← pushD_ok hK D w a] using hp2
      | L =>
        refine ⟨by simp, ?_⟩
        intro y hy'
        simp only [Res.next.injEq] at hy'
        subst hy'
        rw [List.all_eq_true] at hstep
        obtain ⟨p2, hp2, hout⟩ := anyK_inv (hstep _ (popD_ok hK hD a))
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hout
        obtain ⟨⟨e1, e2⟩, hm1, rfl, hm2⟩ := hout
        refine ⟨p2, by simpa [key] using hp2, ?_⟩
        simp only [stk, List.map_cons, labs]
        refine SL.cons (p' := e2) ?_ (SL.cons (p' := p') ?_ hsl')
        · rw [l3, ← headD_toNat] at hm1
          have e0 : (if (w.toNat :: b'.map Bool.toNat).isEmpty then 1 else 0) = 0 := rfl
          rw [e0, srun_cons, Nat.mul_zero, Nat.add_zero]
          exact hm1
        · rw [l2, l3] at hm2
          exact hm2

theorem ctxR_ok (K : Nat) (b : List Bool) : ∃ rest, b = (ctxR K (win K b.tail) (c3 b)).1 ++ rest ∧
    ((ctxR K (win K b.tail) (c3 b)).2 = true → rest = []) := by
  cases b with
  | nil => exact ⟨[], by simp [ctxR, c3]⟩
  | cons y b' =>
    obtain ⟨rest, h1, h2⟩ := kcells_ok K b'
    refine ⟨rest, ?_, ?_⟩
    · cases y <;> simpa [ctxR, c3] using h1
    · cases y <;> simpa [ctxR, c3] using h2

/-- A machine step in the right zone. -/
theorem plain_ok (hK : 0 < K) {a b m o : List Bool} {q : Q} {p' : Nat}
    (hsl' : SL A p' (labs S s0 (a.map Bool.toNat)))
    (hstep : stepP δ K S qn A T ⟨true, q, m, win K b.tail, 0, 0, win K o, drun D (o.drop K)⟩
      (c3 b + 3 * (if (a.map Bool.toNat).isEmpty then 1 else 0) + 6 * srun S s0 (a.map Bool.toNat)) p' = true) :
    plainR δ q a b m o ≠ .stuck ∧ ∀ y, plainR δ q a b m o = .next y → Inv K D S s0 qn A T y := by
  obtain ⟨l1, l2, l3⟩ := lab_parts (c3 b) _ (srun S s0 (a.map Bool.toNat)) (c3_le b) (ite_le (a.map Bool.toNat))
  simp only [stepP, l1, dec_c3] at hstep
  unfold plainR
  cases hd : δ q (b.headD false) with
  | none => simp
  | some t =>
    obtain ⟨w, d, q2⟩ := t
    rw [hd] at hstep
    cases d with
    | R =>
      refine ⟨by simp, ?_⟩
      intro y hy'
      simp only [Res.next.injEq] at hy'
      subst hy'
      rw [List.all_eq_true] at hstep
      obtain ⟨p2, hp2, hout⟩ := anyK_inv (hstep _ (popP_ok hK b.tail))
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hout
      obtain ⟨⟨e1, e2⟩, hm1, rfl, hm2⟩ := hout
      refine ⟨p2, by simpa [key] using hp2, ?_⟩
      simp only [stk, List.map_cons, labs]
      refine SL.cons (p' := e2) ?_ (SL.cons (p' := p') ?_ hsl')
      · rw [l3] at hm1
        have e0 : (if (w.toNat :: a.map Bool.toNat).isEmpty then 1 else 0) = 0 := rfl
        rw [e0, srun_cons, Nat.mul_zero, Nat.add_zero]
        exact hm1
      · rw [l2, l3] at hm2
        exact hm2
    | L =>
      cases a with
      | nil =>
        exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hstep
        have := hstep.1
        simp at this
        omega
      | cons x a' =>
        refine ⟨by simp, ?_⟩
        intro y hy'
        simp only [Res.next.injEq] at hy'
        subst hy'
        simp only [Bool.and_eq_true] at hstep
        obtain ⟨p2, hp2, hsub⟩ := anyK_inv hstep.2
        refine ⟨p2, ?_, ?_⟩
        · simpa [key, pushP_ok hK w b.tail] using hp2
        · simp only [stk, List.map_cons] at hsl' ⊢
          exact SL.of_sub hsub (by simpa [c3] using hsl')

/-- The right zone. -/
theorem step_okR (hc : check δ rr rl K D S s0 qn A T stopA = true) (hK : 0 < K)
    {a b m o : List Bool} {q : Q} (hi : Inv K D S s0 qn A T ⟨.R, a, b, m, o, q⟩) :
    astep δ rr rl ⟨.R, a, b, m, o, q⟩ ≠ .stuck ∧
      ∀ y, astep δ rr rl ⟨.R, a, b, m, o, q⟩ = .next y → Inv K D S s0 qn A T y := by
  obtain ⟨p, hp, hsl⟩ := hi
  have he := entry_of_check hc hp
  simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at he
  obtain ⟨-, he2⟩ := he
  simp only [stk, labs] at hsl
  cases hsl with
  | cons hed hsl' =>
  rename_i p'
  have hstep := he2 _ hed
  simp only [key, ite_true] at hstep
  obtain ⟨l1, l2, l3⟩ := lab_parts (c3 b) _ (srun S s0 (a.map Bool.toNat)) (c3_le b) (ite_le (a.map Bool.toNat))
  cases a with
  | nil =>
    have l2' : (c3 b + 3 * (if (List.map Bool.toNat ([] : List Bool)).isEmpty then 1 else 0) +
        6 * srun S s0 (List.map Bool.toNat ([] : List Bool))) / 3 % 2 = 1 := by rw [l2]; rfl
    simp only [stepR, l1, l2', ite_true] at hstep
    obtain ⟨rest, hr1, hr2⟩ := ctxR_ok K b
    obtain ⟨hy, hn⟩ := findA_ok (rs := rl) (q := q) (m := m) hr2
    cases hf : findA rl q m (ctxR K (win K b.tail) (c3 b)).1 (ctxR K (win K b.tail) (c3 b)).2 with
    | unk => rw [hf] at hstep; simp at hstep
    | yes r =>
      rw [hf] at hstep
      have hfind := hy r hf
      rw [← hr1] at hfind
      simp only [astep, hfind]
      refine ⟨by simp, ?_⟩
      intro y hy'
      simp only [Res.next.injEq] at hy'
      subst hy'
      simp only [List.all_eq_true] at hstep
      obtain ⟨p2, hp2, hacc⟩ := anyK_inv (hstep _ (popsP_ok hK D r.u.length b))
      exact ⟨p2, hp2, SL.of_accepts hacc⟩
    | no =>
      rw [hf] at hstep
      have hfind := hn hf
      rw [← hr1] at hfind
      simp only [astep, hfind]
      exact plain_ok hK hsl' hstep
  | cons x a' =>
    have l2' : (c3 b + 3 * (if (List.map Bool.toNat (x :: a')).isEmpty then 1 else 0) +
        6 * srun S s0 (List.map Bool.toNat (x :: a'))) / 3 % 2 = 0 := by rw [l2]; rfl
    simp only [stepR, l2', Nat.zero_ne_one, ite_false] at hstep
    simp only [astep]
    exact plain_ok hK hsl' hstep

/-- One move of the simulator from the invariant. -/
theorem step_ok (hc : check δ rr rl K D S s0 qn A T stopA = true) (hK : 0 < K) (hD : tabOK D = true)
    {c : ACfg Q} (hi : Inv K D S s0 qn A T c) (hs : stopC K D S s0 stopA c = false) :
    astep δ rr rl c ≠ .stuck ∧ ∀ y, astep δ rr rl c = .next y → Inv K D S s0 qn A T y := by
  obtain ⟨z, a, b, m, o, q⟩ := c
  cases z with
  | L => exact step_okL hc hK hD hi hs
  | R => exact step_okR hc hK hi

end

end Safe
end Zone
end TM
