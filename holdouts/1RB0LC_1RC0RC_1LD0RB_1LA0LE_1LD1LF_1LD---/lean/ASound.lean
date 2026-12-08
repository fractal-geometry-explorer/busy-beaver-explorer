import AStep

/-!
# The abstract visible step is sound

`hasI x a`: the concrete item `x` is described by the abstract item `a`.  The main lemma (`step0A_sound`) says: if the
visible items `V` are described by `vis`, the hidden part below them consists of passed digits `osH`, and
`step0A vis` gives a result, then `step0` on the whole list gives a result whose visible part is described by it.
-/

namespace H83065

def hasI : It → AIt → Prop
  | .d k u v, .d k' u' v' => k = k' ∧ AV.has u u' ∧ AV.has v v'
  | .M, .M => True
  | .Y n, .Y n' => n = n'
  | .I, .I => True
  | _, _ => False

inductive hasIL : List It → List AIt → Prop
  | nil : hasIL [] []
  | cons {x a xs as} : hasI x a → hasIL xs as → hasIL (x :: xs) (a :: as)

theorem hasIL_append {xs ys : List It} {as bs : List AIt} (h1 : hasIL xs as) (h2 : hasIL ys bs) :
    hasIL (xs ++ ys) (as ++ bs) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact hasIL.cons h ih

theorem hasIL_reverse {xs : List It} {as : List AIt} (h : hasIL xs as) : hasIL xs.reverse as.reverse := by
  induction h with
  | nil => exact hasIL.nil
  | cons h _ ih => simpa using hasIL_append ih (hasIL.cons h hasIL.nil)

theorem hasIL_length {xs : List It} {as : List AIt} (h : hasIL xs as) : xs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ## Passed digits -/

theorem passOf_eq (k : Bool) (u v : Nat) :
    passOf (.d k u v) = if k = true ∧ 2 ≤ u ∧ 1 ≤ v then some (u - 2, v - 1) else none := by
  match k, u, v with
  | true, u + 2, v + 1 => simp [passOf]
  | true, 0, _ => simp [passOf]
  | true, 1, _ => simp [passOf]
  | true, _ + 2, 0 => simp [passOf]
  | false, _, _ => simp [passOf]

/-- What `passA` says about `passOf`. -/
def PassRel (x : It) : Option (Option (AV × AV)) → Prop
  | some none => passOf x = none
  | some (some o) => ∃ c, passOf x = some c ∧ AV.has c.1 o.1 ∧ AV.has c.2 o.2
  | none => True

theorem passA_sound {x : It} {a : AIt} (h : hasI x a) : PassRel x (passA a) := by
  match x, a, h with
  | .d k u v, .d k' u' v', h =>
    obtain ⟨rfl, hu, hv⟩ := h
    cases k with
    | false => simp [passA, PassRel, passOf_eq]
    | true =>
      simp only [passA]
      cases e1 : u'.leC 2 with
      | none =>
        cases e2 : v'.leC 1 with
        | none => trivial
        | some b2 =>
          cases b2
          · have := AV.leC_sound hv e2; simp [PassRel, passOf_eq] at this ⊢; omega
          · trivial
      | some b1 =>
        have s1 := AV.leC_sound hu e1
        cases e2 : v'.leC 1 with
        | none => cases b1 <;> simp [PassRel, passOf_eq] at s1 ⊢ <;> omega
        | some b2 =>
          have s2 := AV.leC_sound hv e2
          cases b1 <;> cases b2 <;> simp [PassRel, passOf_eq] at s1 s2 ⊢ <;> (try omega)
          exact ⟨_, _, ⟨⟨s1, s2⟩, rfl, rfl⟩, AV.has_subc 2 hu, AV.has_subc 1 hv⟩
  | .M, .M, _ => simp [passA, PassRel, passOf]
  | .Y _, .Y _, _ => simp [passA, PassRel, passOf]
  | .I, .I, _ => simp [passA, PassRel, passOf]

inductive hasOL : List (Nat × Nat) → List (AV × AV) → Prop
  | nil : hasOL [] []
  | cons {o a os as} : AV.has o.1 a.1 → AV.has o.2 a.2 → hasOL os as → hasOL (o :: os) (a :: as)

theorem splA_sound {X : List It} {Xa : List AIt} (h : hasIL X Xa) {osA : List (AV × AV)} {restA : List AIt}
    (e : splA Xa = some (osA, restA)) : hasOL (spl X).1 osA ∧ hasIL (spl X).2 restA := by
  induction h generalizing osA restA with
  | nil => simp [splA] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨hasOL.nil, hasIL.nil⟩
  | @cons x a xs as hx hxs ih =>
    have hp := passA_sound hx
    simp only [splA] at e
    split at e
    · simp at e
    · rename_i hn
      rw [hn] at hp; simp only [PassRel] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      simp only [spl, hp]; exact ⟨hasOL.nil, hasIL.cons hx hxs⟩
    · rename_i o hn
      rw [hn] at hp; obtain ⟨c, hc, h1, h2⟩ := hp
      cases e2 : splA as with
      | none => simp [e2] at e
      | some r =>
        simp only [e2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        obtain ⟨i1, i2⟩ := ih e2
        simp only [spl, hc]; exact ⟨hasOL.cons h1 h2 i1, i2⟩

theorem spl_pd_append (osH : List (Nat × Nat)) (X : List It) :
    spl (osH.map pd ++ X) = (osH ++ (spl X).1, (spl X).2) := by
  induction osH with
  | nil => rfl
  | cons o os ih => simp only [List.map_cons, List.cons_append, spl]; rw [show passOf (pd o) = some o from rfl]; simp [ih]

theorem bsh_append (y0 : Nat) (xs ys : List (Nat × Nat)) :
    bsh y0 (xs ++ ys) = ((bsh y0 ys).1 ++ (bsh (bsh y0 ys).2 xs).1, (bsh (bsh y0 ys).2 xs).2) := by
  induction xs with
  | nil => simp [bsh]
  | cons o os ih => simp only [List.cons_append, bsh, ih, List.append_assoc]

theorem bshA_sound {y0 : Nat} {ya : AV} (hy : AV.has y0 ya) {os : List (Nat × Nat)} {as : List (AV × AV)}
    (h : hasOL os as) : hasIL (bsh y0 os).1 (bshA ya as).1 ∧ AV.has (bsh y0 os).2 (bshA ya as).2 := by
  induction h with
  | nil => exact ⟨hasIL.nil, hy⟩
  | cons h1 h2 _ ih =>
    simp only [bsh, bshA]
    exact ⟨hasIL_append ih.1 (hasIL.cons ⟨rfl, ih.2, AV.has_addc 2 h1⟩ hasIL.nil), h2⟩

theorem cdA_sound {os : List (Nat × Nat)} {as : List (AV × AV)} (h : hasOL os as) :
    hasIL (os.map cd) (as.map cdA) := by
  induction h with
  | nil => exact hasIL.nil
  | cons h1 h2 _ ih => exact hasIL.cons ⟨rfl, AV.has_addc 2 h1, h2⟩ ih

theorem hasOL_getLast {os : List (Nat × Nat)} {as : List (AV × AV)} (h : hasOL os as) {a : AV × AV}
    (ha : as.getLast? = some a) :
    ∃ o, os.getLast? = some o ∧ AV.has o.1 a.1 ∧ AV.has o.2 a.2 ∧ hasOL os.dropLast as.dropLast := by
  induction h with
  | nil => simp at ha
  | @cons o a' os as h1 h2 hr ih =>
    cases hr with
    | nil => simp at ha; subst ha; exact ⟨o, rfl, h1, h2, hasOL.nil⟩
    | @cons o2 a2 os2 as2 g1 g2 gr =>
      have ha' : (a2 :: as2).getLast? = some a := by simpa [List.getLast?_cons_cons] using ha
      obtain ⟨o', e, i1, i2, i3⟩ := ih ha'
      refine ⟨o', ?_, i1, i2, ?_⟩
      · rw [List.getLast?_cons_cons]; exact e
      · simp only [List.dropLast_cons_cons]; exact hasOL.cons h1 h2 i3

/-- How the concrete result of the special sweep relates to the abstract one, with the hidden passed digits `osH`. -/
def OutRel (osH : List (Nat × Nat)) (a b : Nat) (r : Res) : ARes → Prop
  | (va, .carry) => ∃ V, r = (V ++ (osH.map cd).reverse, a + 2, b + 3) ∧ hasIL V va
  | (va, .over t) => ∃ V tc, r = (V ++ (bsh tc osH).1 ++ [.d true ((bsh tc osH).2 + 1) (a + 1)], b + 4, 1) ∧
      hasIL V va ∧ AV.has tc t

theorem getLast_append_ne {α : Type} (xs ys : List α) (h : ys ≠ []) : (xs ++ ys).getLast? = ys.getLast? := by
  rw [List.getLast?_append]; cases e : ys.getLast? with
  | none => simp at e; exact absurd e h
  | some y => rfl

theorem dropLast_append_ne {α : Type} (xs ys : List α) (h : ys ≠ []) : (xs ++ ys).dropLast = xs ++ ys.dropLast :=
  List.dropLast_append_of_ne_nil h

theorem hasOL_ne {os : List (Nat × Nat)} {as : List (AV × AV)} (h : hasOL os as) (ha : as ≠ []) : os ≠ [] := by
  cases h with
  | nil => exact absurd rfl ha
  | cons => simp

theorem stepTopA_sound (osH : List (Nat × Nat)) {osV : List (Nat × Nat)} {osA : List (AV × AV)} (h : hasOL osV osA)
    (a b : Nat) {ra : ARes} (e : stepTopA osA = some ra) :
    ∃ r, stepTop (osH ++ osV) a b = some r ∧ OutRel osH a b r ra := by
  unfold stepTopA at e
  cases hl : osA.getLast? with
  | none => simp [hl] at e
  | some ta =>
    simp only [hl, Option.some.injEq] at e; subst e
    obtain ⟨o, ho, h1, h2, hd⟩ := hasOL_getLast h hl
    have hne : osV ≠ [] := by intro hv; simp [hv] at ho
    have hs : stepTop (osH ++ osV) a b = some ([.d true 1 (o.1 + 2)] ++ (bsh o.2 (osH ++ osV).dropLast).1
        ++ [.d true ((bsh o.2 (osH ++ osV).dropLast).2 + 1) (a + 1)], b + 4, 1) := by
      unfold stepTop; rw [getLast_append_ne _ _ hne, ho]
    refine ⟨_, hs, ?_⟩
    · obtain ⟨b1, b2⟩ := bshA_sound h2 hd
      refine ⟨[.d true 1 (o.1 + 2)] ++ (bsh o.2 osV.dropLast).1, (bsh o.2 osV.dropLast).2, ?_, ?_, b2⟩
      · rw [dropLast_append_ne _ _ hne, bsh_append]; simp
      · exact hasIL_append (hasIL.cons ⟨rfl, rfl, AV.has_addc 2 h1⟩ hasIL.nil) b1

theorem AV.eqC_sound {x : Nat} {v : AV} {c : Nat} {r : Bool} (h : AV.has x v) (e : v.eqC c = some r) :
    decide (x = c) = r := by
  cases v with
  | ex n => simp only [AV.has, AV.eqC, Option.some.injEq] at h e; subst h e; by_cases hc : x = c <;> simp [hc]
  | ge n =>
    simp only [AV.has, AV.eqC] at h e
    split at e
    · simp only [Option.some.injEq] at e; subst e; simp; omega
    · simp at e

theorem hasIL_getLast {xs : List It} {as : List AIt} (h : hasIL xs as) {a : AIt} (ha : as.getLast? = some a) :
    ∃ x, xs.getLast? = some x ∧ hasI x a ∧ hasIL xs.dropLast as.dropLast := by
  induction h with
  | nil => simp at ha
  | @cons x a' xs as h1 hr ih =>
    cases hr with
    | nil => simp at ha; subst ha; exact ⟨x, rfl, h1, hasIL.nil⟩
    | @cons x2 a2 xs2 as2 g1 gr =>
      have ha' : (a2 :: as2).getLast? = some a := by simpa [List.getLast?_cons_cons] using ha
      obtain ⟨x', e, i1, i3⟩ := ih ha'
      refine ⟨x', ?_, i1, ?_⟩
      · rw [List.getLast?_cons_cons]; exact e
      · simp only [List.dropLast_cons_cons]; exact hasIL.cons h1 i3

theorem insA_sound {P : List It} {Pa : List AIt} (h : hasIL P Pa) {Pa' : List AIt} (e : insA Pa = some Pa') :
    ∃ P', ins P = some P' ∧ hasIL P' Pa' := by
  unfold insA at e
  cases hl : Pa.getLast? with
  | none =>
    simp only [hl, Option.some.injEq] at e; subst e
    have : P = [] := by cases h with | nil => rfl | cons => simp at hl
    subst this
    exact ⟨_, rfl, hasIL.cons ⟨rfl, rfl, rfl⟩ hasIL.nil⟩
  | some xa =>
    obtain ⟨x, hx, hxa, hd⟩ := hasIL_getLast h hl
    simp only [hl] at e
    unfold ins; rw [hx]
    cases ei : insLastA xa with
    | none => simp [ei] at e
    | some la =>
      simp only [ei, Option.map_some, Option.some.injEq] at e; subst e
      match x, xa, hxa, ei with
      | .M, .M, _, ei =>
        simp only [insLastA, Option.some.injEq] at ei; subst ei
        exact ⟨_, rfl, hasIL_append hd (hasIL.cons ⟨rfl, rfl, rfl⟩ hasIL.nil)⟩
      | .Y n, .Y n', hxa, ei =>
        simp only [hasI] at hxa; subst hxa
        simp only [insLastA, Option.some.injEq] at ei; subst ei
        exact ⟨_, rfl, hasIL_append hd (hasIL.cons ⟨rfl, rfl, rfl⟩ hasIL.nil)⟩
      | .d k u v, .d k' u' v', hxa, ei =>
        obtain ⟨rfl, hu, hv⟩ := hxa
        simp only [insLastA] at ei
        cases e1 : v'.leC 1 with
        | none => simp [e1] at ei
        | some c =>
          cases c with
          | false => simp [e1] at ei
          | true =>
            simp only [e1, Option.some.injEq] at ei; subst ei
            have s := AV.leC_sound hv e1; simp at s
            obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
            refine ⟨_, rfl, hasIL_append hd (hasIL.cons ⟨rfl, hu, ?_⟩ (hasIL.cons trivial hasIL.nil))⟩
            simpa using AV.has_subc 1 hv
      | .I, .I, _, ei => simp [insLastA] at ei

theorem map_cd_append (xs ys : List (Nat × Nat)) :
    ((xs ++ ys).map cd).reverse = (ys.map cd).reverse ++ (xs.map cd).reverse := by simp

theorem stepB_carry_eq (os : List (Nat × Nat)) (u w : Nat) (prevR : List It) (a b : Nat) :
    stepB os (.d false u (w + 1)) prevR a b = some (prevR.reverse ++ [.d true (u + 1) w] ++ (os.map cd).reverse, a + 2, b + 3) :=
  rfl

theorem carry_out (osH osV : List (Nat × Nat)) {osA : List (AV × AV)} (hos : hasOL osV osA) {X : List It} {Xa : List AIt}
    (hX : hasIL X Xa) (a b : Nat) :
    OutRel osH a b (X ++ ((osH ++ osV).map cd).reverse, a + 2, b + 3) (Xa ++ (osA.map cdA).reverse, .carry) := by
  refine ⟨X ++ (osV.map cd).reverse, ?_, hasIL_append hX (hasIL_reverse (cdA_sound hos))⟩
  rw [map_cd_append]; simp

theorem over_out (osH osV : List (Nat × Nat)) {osA : List (AV × AV)} (hos : hasOL osV osA) {X : List It}
    {Xa : List AIt} (hX : hasIL X Xa) {y : Nat} {ya : AV} (hy : AV.has y ya) (a b : Nat) :
    OutRel osH a b (X ++ (bsh y (osH ++ osV)).1 ++ [.d true ((bsh y (osH ++ osV)).2 + 1) (a + 1)], b + 4, 1)
      (Xa ++ (bshA ya osA).1, .over (bshA ya osA).2) := by
  obtain ⟨b1, b2⟩ := bshA_sound hy hos
  refine ⟨X ++ (bsh y osV).1, (bsh y osV).2, ?_, hasIL_append hX b1, b2⟩
  rw [bsh_append]; simp

theorem stepBA_sound (osH : List (Nat × Nat)) {osV : List (Nat × Nat)} {osA : List (AV × AV)} (hos : hasOL osV osA)
    {blk : It} {blkA : AIt} (hb : hasI blk blkA) {prevR : List It} {prevRA : List AIt} (hp : hasIL prevR prevRA)
    (a b : Nat) {ra : ARes} (e : stepBA osA blkA prevRA = some ra)
    (hM : ∀ ra', stepMA osA prevRA = some ra' → blk = .M → ∃ r, stepB (osH ++ osV) blk prevR a b = some r ∧ OutRel osH a b r ra') :
    ∃ r, stepB (osH ++ osV) blk prevR a b = some r ∧ OutRel osH a b r ra := by
  match blk, blkA, hb with
  | .d false u v, .d false u' v', hb =>
    obtain ⟨-, hu, hv⟩ := hb
    simp only [stepBA] at e
    split at e
    · rename_i c1 _ _ e1
      simp only [Option.some.injEq] at e; subst e
      have s := AV.leC_sound hv e1; simp at s
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      refine ⟨_, stepB_carry_eq _ u w prevR a b, ?_⟩
      have := carry_out osH osV hos
        (hasIL_append (hasIL_reverse hp) (hasIL.cons (x := .d true (u + 1) w) (a := AIt.d true (u'.addc 1) (v'.subc 1)) ⟨rfl, AV.has_addc 1 hu, by simpa using AV.has_subc 1 hv⟩ hasIL.nil)) a b
      simpa using this
    · rename_i e1 e2 e3
      have s1 := AV.leC_sound hv e1; have s2 := AV.eqC_sound hv e2; have s3 := AV.leC_sound hu e3
      simp at s1 s2 s3; subst s2
      split at e
      · rename_i _ topA n hgl
        simp only [Option.some.injEq] at e; subst e
        simp only [AV.has] at hu; subst hu
        obtain ⟨o, ho, h1, h2, hd⟩ := hasOL_getLast hos hgl
        have hne : osV ≠ [] := by intro hv; simp [hv] at ho
        have hs : stepB (osH ++ osV) (.d false (n + 1) 0) prevR a b = some (prevR.reverse ++ [.Y n, .d true 1 (o.1 + 2)]
            ++ (bsh o.2 (osH ++ osV).dropLast).1 ++ [.d true ((bsh o.2 (osH ++ osV).dropLast).2 + 1) (a + 1)], b + 4, 1) := by
          simp only [stepB]; rw [getLast_append_ne _ _ hne, ho]
        refine ⟨_, hs, ?_⟩
        rw [dropLast_append_ne _ _ hne]
        have := over_out osH osV.dropLast hd
          (hasIL_append (hasIL_reverse hp) (hasIL.cons (x := .Y n) (a := .Y n) rfl
            (hasIL.cons (x := .d true 1 (o.1 + 2)) (a := AIt.d true (.ex 1) (topA.1.addc 2)) ⟨rfl, rfl, AV.has_addc 2 h1⟩ hasIL.nil))) h2 a b
        simpa using this
      · simp at e
    · simp at e
  | .d true u V, .d true u' V', hb =>
    obtain ⟨-, hu, hV⟩ := hb
    simp only [stepBA] at e
    split at e
    · rename_i e1 e2
      have s1 := AV.eqC_sound hu e1; have s2 := AV.leC_sound hV e2
      simp at s1 s2; subst s1
      obtain ⟨w, rfl⟩ : ∃ w, V = w + 1 := ⟨V - 1, by omega⟩
      cases ei : insA prevRA.reverse with
      | none => simp [ei] at e
      | some Pa =>
        simp only [ei, Option.some.injEq] at e; subst e
        obtain ⟨P', hP', hPa⟩ := insA_sound (hasIL_reverse hp) ei
        have hs : stepB (osH ++ osV) (.d true 1 (w + 1)) prevR a b
            = some (P' ++ (bsh w (osH ++ osV)).1 ++ [.d true ((bsh w (osH ++ osV)).2 + 1) (a + 1)], b + 4, 1) := by
          simp only [stepB, insR, hP']
        refine ⟨_, hs, ?_⟩
        have := over_out osH osV hos hPa (y := w) (ya := V'.subc 1) (by simpa using AV.has_subc 1 hV) a b
        simpa using this
    · simp at e
  | .M, .M, _ => exact hM ra (by simpa [stepBA] using e) rfl
  | .Y _, .Y _, _ => simp [stepBA] at e
  | .I, .I, _ => simp [stepBA] at e
  | .d false _ _, .d true _ _, hb => exact absurd hb.1 (by simp)
  | .d true _ _, .d false _ _, hb => exact absurd hb.1 (by simp)


theorem stepWalkA_sound (osH : List (Nat × Nat)) {osV : List (Nat × Nat)} {osA : List (AV × AV)} (hos : hasOL osV osA)
    {u v : Nat} {ua va : AV} (hu : AV.has u ua) (hv : AV.has v va) {W : List (Nat × Nat)} {WA : List (AV × AV)}
    (hW : hasOL W WA) {rest2 : List It} {rest2A : List AIt} (hr : hasIL rest2 rest2A) (a b : Nat) {ra : ARes}
    (e : stepWalkA osA ua va WA rest2A = some ra) :
    ∃ r, stepWalk (osH ++ osV) u v W rest2 a b = some r ∧ OutRel osH a b r ra := by
  have hW' : hasOL ((u, v + 1) :: W) ((ua, va.addc 1) :: WA) := hasOL.cons hu (AV.has_addc 1 hv) hW
  match rest2, rest2A, hr with
  | _, [], _ => simp [stepWalkA] at e
  | _, .M :: _, _ => simp [stepWalkA] at e
  | _, .Y _ :: _, _ => simp [stepWalkA] at e
  | _, .I :: _, _ => simp [stepWalkA] at e
  | .M :: _, .d _ _ _ :: _, .cons hx _ => simp [hasI] at hx
  | .Y _ :: _, .d _ _ _ :: _, .cons hx _ => simp [hasI] at hx
  | .I :: _, .d _ _ _ :: _, .cons hx _ => simp [hasI] at hx
  | .d true _ _ :: _, .d false _ _ :: _, .cons hx _ => exact absurd hx.1 (by simp)
  | .d false _ _ :: _, .d true _ _ :: _, .cons hx _ => exact absurd hx.1 (by simp)
  | .d false x y :: p3, .d false x' y' :: p3A, .cons hx hp3 =>
    obtain ⟨-, hx', hy'⟩ := hx
    simp only [stepWalkA] at e
    split at e
    · rename_i e1
      simp only [Option.some.injEq] at e; subst e
      have s := AV.leC_sound hy' e1; simp at s
      obtain ⟨w, rfl⟩ : ∃ w, y = w + 2 := ⟨y - 2, by omega⟩
      refine ⟨_, rfl, ?_⟩
      have := over_out osH osV hos
        (hasIL_append (hasIL_append (hasIL_reverse hp3)
          (hasIL.cons (x := .d true (x + 1) (w + 1)) (a := AIt.d true (x'.addc 1) (y'.subc 1))
            ⟨rfl, AV.has_addc 1 hx', by simpa using AV.has_subc 1 hy'⟩ hasIL.nil))
          (hasIL_reverse (cdA_sound hW'))) (y := 0) (ya := .ex 0) rfl a b
      simpa using this
    · simp at e
  | .d true u1 V :: p3, .d true u1' V' :: p3A, .cons hx hp3 =>
    obtain ⟨-, hu1, hV⟩ := hx
    simp only [stepWalkA] at e
    split at e
    · rename_i e1 e2
      have s1 := AV.eqC_sound hu1 e1; have s2 := AV.leC_sound hV e2
      simp at s1 s2; subst s1
      obtain ⟨w, rfl⟩ : ∃ w, V = w + 1 := ⟨V - 1, by omega⟩
      cases ei : insA p3A.reverse with
      | none => simp [ei] at e
      | some Pa =>
        simp only [ei, Option.some.injEq] at e; subst e
        obtain ⟨P', hP', hPa⟩ := insA_sound (hasIL_reverse hp3) ei
        have hs : stepWalk (osH ++ osV) u v W (.d true 1 (w + 1) :: p3) a b
            = some (P' ++ (bsh w ((u, v + 1) :: W)).1 ++ [.d false (v + 1) 0] ++ ((osH ++ osV).map cd).reverse, a + 2, b + 3) := by
          simp only [stepWalk, insR, hP']
        refine ⟨_, hs, ?_⟩
        obtain ⟨b1, -⟩ := bshA_sound (y0 := w) (ya := V'.subc 1) (by simpa using AV.has_subc 1 hV) hW'
        have := carry_out osH osV hos
          (hasIL_append (hasIL_append hPa b1)
            (hasIL.cons (x := .d false (v + 1) 0) (a := AIt.d false (va.addc 1) (.ex 0)) ⟨rfl, AV.has_addc 1 hv, rfl⟩ hasIL.nil)) a b
        simpa using this
    · simp at e

theorem stepMA_sound (osH : List (Nat × Nat)) {osV : List (Nat × Nat)} {osA : List (AV × AV)} (hos : hasOL osV osA)
    {prevR : List It} {prevRA : List AIt} (hp : hasIL prevR prevRA) (a b : Nat) {ra : ARes}
    (e : stepMA osA prevRA = some ra) :
    ∃ r, stepM (osH ++ osV) prevR a b = some r ∧ OutRel osH a b r ra := by
  match prevR, prevRA, hp with
  | _, [], _ => simp [stepMA] at e
  | _, .M :: _, _ => simp [stepMA] at e
  | _, .Y _ :: _, _ => simp [stepMA] at e
  | _, .I :: _, _ => simp [stepMA] at e
  | .M :: _, .d _ _ _ :: _, .cons hx _ => simp [hasI] at hx
  | .Y _ :: _, .d _ _ _ :: _, .cons hx _ => simp [hasI] at hx
  | .I :: _, .d _ _ _ :: _, .cons hx _ => simp [hasI] at hx
  | .d k u v :: p2, .d k' u' v' :: p2A, .cons hx hp2 =>
    obtain ⟨hk, hu, hv⟩ := hx
    subst hk
    simp only [stepMA] at e
    split at e
    · rename_i e1 e3
      have s1 := AV.eqC_sound hu e1; have s3 := AV.leC_sound hv e3
      simp at s1 s3; subst s1
      obtain ⟨V, rfl⟩ : ∃ V, v = V + 1 := ⟨v - 1, by omega⟩
      by_cases h0 : p2A = []
      · subst h0
        cases hp2
        simp only [ite_true, Option.some.injEq] at e; subst e
        have hs : stepM (osH ++ osV) [.d true 1 (V + 1)] a b
            = some ([.d true 1 1, .d false (V + 1) 0] ++ ((osH ++ osV).map cd).reverse, a + 2, b + 3) := by
          simp [stepM]
        refine ⟨_, hs, ?_⟩
        have := carry_out osH osV hos (X := [.d true 1 1, .d false (V + 1) 0])
          (Xa := [AIt.d true (.ex 1) (.ex 1), AIt.d false v' (.ex 0)])
          (hasIL.cons ⟨rfl, rfl, rfl⟩ (hasIL.cons ⟨rfl, hv, rfl⟩ hasIL.nil)) a b
        simpa using this
      · have hne : p2 ≠ [] := by
          intro h; subst h; cases hp2; exact h0 rfl
        simp only [h0, ite_false] at e
        cases ei : insA p2A.reverse with
        | none => simp [ei] at e
        | some Pa =>
          simp only [ei, Option.some.injEq] at e; subst e
          obtain ⟨P', hP', hPa⟩ := insA_sound (hasIL_reverse hp2) ei
          have hs : stepM (osH ++ osV) (.d true 1 (V + 1) :: p2) a b
              = some (P' ++ [.d false (V + 1) 0] ++ ((osH ++ osV).map cd).reverse, a + 2, b + 3) := by
            simp only [stepM, hne, ite_false, insR, hP']
          refine ⟨_, hs, ?_⟩
          have := carry_out osH osV hos
            (hasIL_append hPa (hasIL.cons (x := .d false (V + 1) 0) (a := AIt.d false v' (.ex 0)) ⟨rfl, hv, rfl⟩ hasIL.nil)) a b
          simpa using this
    · rename_i e3
      have s3 := AV.leC_sound hv e3
      simp at s3
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      simp only [Option.some.injEq] at e; subst e
      have hs : stepM (osH ++ osV) (.d false u (w + 1) :: p2) a b
          = some (p2.reverse ++ [.d true (u + 1) (w + 1)] ++ (bsh 0 (osH ++ osV)).1
              ++ [.d true ((bsh 0 (osH ++ osV)).2 + 1) (a + 1)], b + 4, 1) := by
        simp only [stepM]
      refine ⟨_, hs, ?_⟩
      have := over_out osH osV hos
        (hasIL_append (hasIL_reverse hp2)
          (hasIL.cons (x := .d true (u + 1) (w + 1)) (a := AIt.d true (u'.addc 1) v') ⟨rfl, AV.has_addc 1 hu, hv⟩ hasIL.nil))
        (y := 0) (ya := .ex 0) rfl a b
      simpa using this
    · rename_i e1 e2 e3
      have s1 := AV.eqC_sound hu e1; have s2 := AV.leC_sound hu e2; have s3 := AV.leC_sound hv e3
      simp at s1 s2 s3
      obtain ⟨u0, rfl⟩ : ∃ u0, u = u0 + 2 := ⟨u - 2, by omega⟩
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      cases es : splA p2A with
      | none => simp [es] at e
      | some pr =>
        obtain ⟨W, rest2⟩ := pr
        simp only [es] at e
        obtain ⟨hW, hr⟩ := splA_sound hp2 es
        have hs : stepM (osH ++ osV) (.d true (u0 + 2) (w + 1) :: p2) a b
            = stepWalk (osH ++ osV) u0 w (spl p2).1 (spl p2).2 a b := by
          simp only [stepM]
        rw [hs]
        exact stepWalkA_sound osH hos (by simpa using AV.has_subc 2 hu) (by simpa using AV.has_subc 1 hv) hW hr a b e
    · simp at e


/-- The special sweep on the visible items, with the hidden digits `osH` passed below them. -/
theorem step0A_sound (osH : List (Nat × Nat)) {V1 : List It} {vis : List AIt} (h : hasIL V1 vis) (a b : Nat) {ra : ARes}
    (e : step0A vis = some ra) :
    ∃ r, step0 (V1 ++ (osH.map pd).reverse) a b = some r ∧ OutRel osH a b r ra := by
  unfold step0A at e
  cases es : splA vis.reverse with
  | none => simp [es] at e
  | some pr =>
    obtain ⟨osA, rest⟩ := pr
    simp only [es] at e
    obtain ⟨hos, hr⟩ := splA_sound (hasIL_reverse h) es
    have hs : step0 (V1 ++ (osH.map pd).reverse) a b = stepR (osH ++ (spl V1.reverse).1) (spl V1.reverse).2 a b := by
      simp only [step0, List.reverse_append, List.reverse_reverse, spl_pd_append]
    rw [hs]
    generalize (spl V1.reverse).1 = osV at hos ⊢
    generalize (spl V1.reverse).2 = rest0 at hr ⊢
    cases hr with
    | nil => exact stepTopA_sound osH hos a b e
    | cons hx hp =>
      exact stepBA_sound osH hos hx hp a b e (fun ra' e' hM => by subst hM; exact stepMA_sound osH hos hp a b e')


/-! ## `normalize` on the visible items -/

theorem scanHd2_sound {x : It} {a : AIt} (hx : hasI x a) {xs : List It} {as : List AIt} (hr : hasIL xs as)
    {l : List AIt} (e : scanHd.scanHd2 a as = .merge l) :
    ∃ l', hasIL l' l ∧ ∀ X, enc (x :: xs) X = enc l' X := by
  unfold scanHd.scanHd2 at e
  split at e
  · rename_i k u' v' u0 v r2
    split at e
    · rename_i e1
      simp only [Hd.merge.injEq] at e; subst e
      match x, xs, hx, hr with
      | .d k1 U V1, .d k2 U0 V2 :: xs2, hx, .cons hy hr2 =>
        obtain ⟨rfl, hU, hV1⟩ := hx
        obtain ⟨hk2, hU0, hV2⟩ := hy
        subst hk2
        have s := AV.eqC_sound hU0 e1; simp at s; subst s
        refine ⟨.d k1 U (V1 + V2) :: xs2, hasIL.cons ⟨rfl, hU, AV.has_add hV1 hV2⟩ hr2, fun X => ?_⟩
        simp only [enc]; rw [iw_d_zero']
      | .M, _, hx, _ => simp [hasI] at hx
      | .Y _, _, hx, _ => simp [hasI] at hx
      | .I, _, hx, _ => simp [hasI] at hx
      | .d _ _ _, [], _, hr => cases hr
      | .d _ _ _, .M :: _, _, .cons hy _ => simp [hasI] at hy
      | .d _ _ _, .Y _ :: _, _, .cons hy _ => simp [hasI] at hy
      | .d _ _ _, .I :: _, _, .cons hy _ => simp [hasI] at hy
    · simp at e
    · simp at e
  · simp at e

theorem scanHd_sound {x : It} {a : AIt} (hx : hasI x a) {xs : List It} {as : List AIt} (hr : hasIL xs as)
    {l : List AIt} (e : scanHd a as = .merge l) :
    ∃ l', hasIL l' l ∧ ((∀ X, enc (x :: xs) X = enc l' X) ∨ ∃ u, x :: xs = l' ++ [.d true u 0]) := by
  unfold scanHd at e
  split at e
  · rename_i u v
    split at e
    · simp at e
    · rename_i e1
      split at e
      · simp only [Hd.merge.injEq] at e; subst e
        cases hr
        match x, hx with
        | .d k U V, hx =>
          obtain ⟨hk, -, hV⟩ := hx
          subst hk
          have s := AV.eqC_sound hV e1; simp at s; subst s
          exact ⟨[], hasIL.nil, .inr ⟨U, rfl⟩⟩
      · rename_i k u2 v2 r'
        simp only [Hd.merge.injEq] at e; subst e
        match x, xs, hx, hr with
        | .d k1 U V, .d k2 U2 V2 :: xs2, hx, .cons hy hr2 =>
          obtain ⟨hk, hU, hV⟩ := hx
          obtain ⟨hk2, hU2, hV2⟩ := hy
          subst hk hk2
          have s := AV.eqC_sound hV e1; simp at s; subst s
          refine ⟨.d k2 (U2 + U) V2 :: xs2, hasIL.cons ⟨rfl, AV.has_add hU2 hU, hV2⟩ hr2, .inl fun X => ?_⟩
          simp only [enc]; rw [iw_d_zero]
        | .d _ _ _, .M :: _, _, .cons hy _ => simp [hasI] at hy
        | .d _ _ _, .Y _ :: _, _, .cons hy _ => simp [hasI] at hy
        | .d _ _ _, .I :: _, _, .cons hy _ => simp [hasI] at hy
        | .M, _, hx, _ => simp [hasI] at hx
        | .Y _, _, hx, _ => simp [hasI] at hx
        | .I, _, hx, _ => simp [hasI] at hx
      · obtain ⟨l', h1, h2⟩ := scanHd2_sound hx hr e
        exact ⟨l', h1, .inl h2⟩
    · obtain ⟨l', h1, h2⟩ := scanHd2_sound hx hr e
      exact ⟨l', h1, .inl h2⟩
  · obtain ⟨l', h1, h2⟩ := scanHd2_sound hx hr e
    exact ⟨l', h1, .inl h2⟩

theorem scanA_sound {x : List It} {xa : List AIt} (h : hasIL x xa) {la : List AIt} (e : scanA xa = some (some la)) :
    ∃ l, hasIL l la ∧ ((∀ X, enc x X = enc l X) ∨ ∃ u, x = l ++ [.d true u 0]) := by
  induction h generalizing la with
  | nil => simp [scanA] at e
  | @cons y a ys as hy hr ih =>
    unfold scanA at e
    split at e
    · rename_i l hs
      simp only [Option.some.injEq] at e; subst e
      exact scanHd_sound hy hr hs
    · simp at e
    · cases es : scanA as with
      | none => simp [es] at e
      | some o =>
        cases o with
        | none => simp [es] at e
        | some l0 =>
          simp only [es, Option.map_some, Option.some.injEq] at e; subst e
          obtain ⟨l, hl, hc⟩ := ih es
          refine ⟨y :: l, hasIL.cons hy hl, ?_⟩
          rcases hc with hc | ⟨u, hc⟩
          · exact .inl fun X => by simp only [enc]; exact hc _
          · exact .inr ⟨u, by simp [hc]⟩

end H83065
