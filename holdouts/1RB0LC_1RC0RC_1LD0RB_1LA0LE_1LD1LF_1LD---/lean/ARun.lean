import ASound

/-!
# The abstract visible run simulates the machine

`nextKA_sound`: the abstract number of arrivals is the concrete `nextK`.  `normA_sound`, `cutA_sound`: normalizing
and cutting the visible items keep the tape.  `avstep_sim`/`avrun_sim`: under explicit hypotheses on the hidden part
(`HidHyp`), every abstract visible event is followed by the machine.
-/

namespace H83065

/-! ## `nextK` -/

def candC (k : Bool) (u v i X : Nat) : Nat :=
  2 ^ i - X % 2 ^ i + min (v - 1) (min (if k && u < 2 then 0 else v - 1) (if !k && u == 0 then 1 else v - 1)) * 2 ^ i

theorem m2A_sound {u m1 : Nat} {ua m1a : AV} (hu : AV.has u ua) (hm : AV.has m1 m1a) (k : Bool) {r : AV}
    (e : m2A k ua m1a = some r) : AV.has (if k && u < 2 then 0 else m1) r := by
  unfold m2A at e
  cases k with
  | false => simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at e; subst e; simpa using hm
  | true =>
    simp only [ite_true] at e
    split at e
    · rename_i h; have s := AV.leC_sound hu h
      simp only [Option.some.injEq] at e; subst e; simp at s; simp [show ¬ u < 2 by omega, hm]
    · rename_i h; have s := AV.leC_sound hu h
      simp only [Option.some.injEq] at e; subst e; simp at s; simp [s, AV.has]
    · simp at e

theorem m3A_sound {u m1 : Nat} {ua m1a : AV} (hu : AV.has u ua) (hm : AV.has m1 m1a) (k : Bool) {r : AV}
    (e : m3A k ua m1a = some r) : AV.has (if !k && u == 0 then 1 else m1) r := by
  unfold m3A at e
  cases k with
  | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at e; subst e; simpa using hm
  | false =>
    simp only [Bool.not_false, ite_true] at e
    split at e
    · rename_i h; have s := AV.leC_sound hu h
      simp only [Option.some.injEq] at e; subst e; simp at s; simp [show u ≠ 0 by omega, hm]
    · rename_i h; have s := AV.leC_sound hu h
      simp only [Option.some.injEq] at e; subst e; simp at s; simp [show u = 0 by omega, AV.has]
    · simp at e

theorem candA_sound {u v : Nat} {ua va : AV} (hu : AV.has u ua) (hv : AV.has v va) (k : Bool) (i X : Nat) {c : AV}
    (e : candA k ua va i X = some c) : AV.has (candC k u v i X) c := by
  unfold candA at e
  have hm := AV.has_subc 1 hv
  split at e
  · rename_i m2 m3 e2 e3
    have s2 := m2A_sound hu hm k e2; have s3 := m3A_sound hu hm k e3
    split at e
    · rename_i m23 e23
      have s23 := AV.min?_sound s2 s3 e23
      cases e1 : AV.min? (va.subc 1) m23 with
      | none => simp [e1] at e
      | some m =>
        simp only [e1, Option.map_some, Option.some.injEq] at e; subst e
        have s := AV.min?_sound hm s23 e1
        exact AV.has_add rfl (AV.has_mulc _ s)
    · simp at e
  · simp at e

/-- The candidates as a relation between a concrete and an abstract list. -/
inductive CR : List Nat → List (Option AV) → Prop
  | nil : CR [] []
  | cons {c a cs as} : (∀ v, a = some v → AV.has c v) → CR cs as → CR (c :: cs) (a :: as)

theorem hasL_length {ds : List Dig} {as : List ADig} (h : hasL ds as) : ds.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem X_eq {ds : List Dig} {as : List ADig} (h : hasL ds as) (n : Nat) :
    (ds.zipIdx n).map (fun (d, i) => d.1.toNat * 2 ^ i) = (as.zipIdx n).map (fun (d, i) => d.1.toNat * 2 ^ i) := by
  induction h generalizing n with
  | nil => rfl
  | cons hd _ ih => simp only [List.zipIdx_cons, List.map_cons, ih, hd.1]

theorem cands_CR {ds : List Dig} {as : List ADig} (h : hasL ds as) (X n : Nat) :
    CR ((ds.zipIdx n).map fun ((k, u, v), i) => candC k u v i X) ((as.zipIdx n).map fun ((k, u, v), i) => candA k u v i X) := by
  induction h generalizing n with
  | nil => exact CR.nil
  | @cons d a _ _ hd _ ih =>
    obtain ⟨k, u, v⟩ := d; obtain ⟨k', u', v'⟩ := a
    obtain ⟨h1, h2, h3⟩ := hd
    simp only at h1 h2 h3; subst h1
    exact CR.cons (fun c e => candA_sound h2 h3 k n X e) (ih _)

theorem foldl_min_le (l : List Nat) (init : Nat) : l.foldl min init ≤ init ∧ ∀ x ∈ l, l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (min init y)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, by omega, h2⟩

theorem foldl_min_mem (l : List Nat) (init : Nat) : l.foldl min init = init ∨ l.foldl min init ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min init y) with h | h
    · rw [h]; by_cases hy : init ≤ y
      · left; omega
      · right; left; omega
    · right; right; exact h

theorem CR_ex {cs : List Nat} {as : List (Option AV)} (h : CR cs as) {n : Nat} (hn : n ∈ as.filterMap exOf) : n ∈ cs := by
  induction h with
  | nil => simp at hn
  | @cons c a _ _ hc _ ih =>
    simp only [List.filterMap_cons] at hn
    cases e : exOf a with
    | none => simp only [e] at hn; exact List.mem_cons_of_mem _ (ih hn)
    | some n' =>
      simp only [e, List.mem_cons] at hn
      rcases hn with hn | hn
      · subst hn
        match a, e with
        | some (.ex n'), rfl => exact List.mem_cons.2 (.inl (hc _ rfl).symm)
      · exact List.mem_cons_of_mem _ (ih hn)

theorem CR_mem {cs : List Nat} {as : List (Option AV)} (h : CR cs as) {c : Nat} (hc : c ∈ cs) :
    ∃ a ∈ as, ∀ v, a = some v → AV.has c v := by
  induction h with
  | nil => simp at hc
  | @cons c' a _ _ hc' _ ih =>
    simp only [List.mem_cons] at hc
    rcases hc with hc | hc
    · subst hc; exact ⟨a, List.mem_cons_self .., hc'⟩
    · obtain ⟨a', ha', h'⟩ := ih hc; exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem minCandA_sound {cs : List Nat} {as : List (Option AV)} (h : CR cs as) (init : Nat) {m : Nat}
    (e : minCandA init as = some m) : cs.foldl min init = m := by
  unfold minCandA at e
  simp only at e
  split at e
  · rename_i hall
    simp only [Option.some.injEq] at e
    have hall' : ∀ a ∈ as, geOK m a = true := by rw [← e]; exact List.all_eq_true.1 hall
    subst e
    apply Nat.le_antisymm
    · rcases foldl_min_mem (as.filterMap exOf) init with h1 | h1
      · rw [h1]; exact (foldl_min_le cs init).1
      · exact (foldl_min_le cs init).2 _ (CR_ex h h1)
    · rcases foldl_min_mem cs init with h1 | h1
      · rw [h1]; exact (foldl_min_le _ init).1
      · obtain ⟨a, ha, hca⟩ := CR_mem h h1
        have hg := hall' a ha
        match a, hg, hca with
        | some (.ex n), _, hca =>
          have := hca _ rfl; simp only [AV.has] at this; rw [this]
          apply (foldl_min_le _ init).2
          rw [List.mem_filterMap]; exact ⟨_, ha, rfl⟩
        | some (.ge n), hg, hca =>
          have := hca _ rfl; simp only [AV.has] at this; simp [geOK] at hg; omega
  · simp at e

theorem nextKA_sound {ds : List Dig} {as : List ADig} (h : hasL ds as) {m : Nat} (e : nextKA as = some m) :
    nextK ds = m := by
  unfold nextKA at e
  simp only at e
  cases e2 : minCandA (2 ^ as.length - (as.zipIdx.map fun (d, i) => d.1.toNat * 2 ^ i).sum)
      (as.zipIdx.map fun ((k, u, v), i) => candA k u v i (as.zipIdx.map fun (d, i) => d.1.toNat * 2 ^ i).sum) with
  | none => simp [e2] at e
  | some m0 =>
    simp only [e2, Option.map_some, Option.some.injEq] at e; subst e
    have hX := X_eq h 0
    have hc := cands_CR h (as.zipIdx.map fun (d, i) => d.1.toNat * 2 ^ i).sum 0
    have := minCandA_sound hc _ e2
    unfold nextK
    rw [hasL_length h, hX]
    unfold candC at this
    rw [← this]


/-! ## Bottom digits -/

theorem splDA_sound {X : List It} {Xa : List AIt} (h : hasIL X Xa) :
    hasL (splD X).1 (splDA Xa).1 ∧ hasIL (splD X).2 (splDA Xa).2 := by
  induction h with
  | nil => exact ⟨hasL.nil, hasIL.nil⟩
  | @cons x a xs as hx hr ih =>
    match x, a, hx with
    | .d k u v, .d k' u' v', hx =>
      obtain ⟨hk, hu, hv⟩ := hx
      subst hk
      exact ⟨hasL.cons ⟨rfl, hu, hv⟩ ih.1, ih.2⟩
    | .M, .M, _ => exact ⟨hasL.nil, hasIL.cons trivial hr⟩
    | .Y n, .Y n', hx => exact ⟨hasL.nil, hasIL.cons hx hr⟩
    | .I, .I, _ => exact ⟨hasL.nil, hasIL.cons trivial hr⟩

theorem segA_sound {ds : List Dig} {as : List ADig} (h : hasL ds as) : hasIL (seg ds) (segA as) := by
  have : hasIL (ds.map dg) (as.map fun d => AIt.d d.1 d.2.1 d.2.2) := by
    induction h with
    | nil => exact hasIL.nil
    | cons hd _ ih => exact hasIL.cons hd ih
  exact hasIL_reverse this

/-! ## `normalize` and the cut -/

theorem Kc_enc {V l : List It} (h : ∀ X, enc V X = enc l X) (H : List It) (a b : Nat) :
    Kc (V ++ H) a b = Kc (l ++ H) a b := by
  simp only [Kc, enc_append, h]

/-- Merging the last visible item `d1(u, 0)` into the hidden part. -/
def MergeHyp (Inv : List It → Nat → Nat → Prop) : Prop :=
  ∀ H a b u, Inv H a b → ∃ H' a', (∀ l, Kc (l ++ .d true u 0 :: H) a b = Kc (l ++ H') a' b) ∧ Inv H' a' b

theorem normA_sound {Inv : List It → Nat → Nat → Prop} (hm : MergeHyp Inv) (n : Nat) {vis vis' : List AIt}
    (e : normA n vis = some vis') {V H : List It} {a b : Nat} (hV : hasIL V vis) (hI : Inv H a b) :
    ∃ V' H' a', hasIL V' vis' ∧ Inv H' a' b ∧ Kc (V ++ H) a b = Kc (V' ++ H') a' b := by
  induction n generalizing vis V H a with
  | zero => simp [normA] at e
  | succ n ih =>
    simp only [normA] at e
    split at e
    · simp at e
    · simp only [Option.some.injEq] at e; subst e; exact ⟨V, H, a, hV, hI, rfl⟩
    · rename_i vis1 e1
      suffices ∃ V1 H1 a1, hasIL V1 vis1 ∧ Inv H1 a1 b ∧ Kc (V ++ H) a b = Kc (V1 ++ H1) a1 b by
        obtain ⟨V1, H1, a1, h1, h2, h3⟩ := this
        obtain ⟨V', H', a', h4, h5, h6⟩ := ih e h1 h2
        exact ⟨V', H', a', h4, h5, h3.trans h6⟩
      unfold norm1A at e1
      split at e1
      · rename_i r
        simp only [Option.some.injEq] at e1; subst e1
        match V, hV with
        | .I :: r', .cons _ hr =>
          refine ⟨.d false 0 1 :: r', H, a, hasIL.cons ⟨rfl, rfl, rfl⟩ hr, hI, ?_⟩
          exact (norm1_tape (.I :: (r' ++ H)) a _ rfl b).symm
      · rename_i r
        simp only [Option.some.injEq] at e1; subst e1
        match V, hV with
        | .d k u v :: .M :: r', .cons hx (.cons _ hr) =>
          obtain ⟨hk, hu, hv⟩ := hx
          simp only [AV.has] at hk hu hv; subst hk hu hv
          refine ⟨.d false 0 1 :: .d false 0 1 :: r', H, a,
            hasIL.cons ⟨rfl, rfl, rfl⟩ (hasIL.cons ⟨rfl, rfl, rfl⟩ hr), hI, ?_⟩
          exact (norm1_tape (.d true 1 0 :: .M :: (r' ++ H)) a _ rfl b).symm
      · obtain ⟨l, hl, hc⟩ := scanA_sound hV e1
        rcases hc with hc | ⟨u, hc⟩
        · exact ⟨l, H, a, hl, hI, Kc_enc hc H a b⟩
        · obtain ⟨H', a', hK, hI'⟩ := hm H a b u hI
          refine ⟨l, H', a', hl, hI', ?_⟩
          rw [hc, List.append_assoc]; exact hK l

theorem cutA_sound {V : List It} {vis : List AIt} (h : hasIL V vis) :
    ∃ Vk Vm Xa, V = Vk ++ Vm ∧ hasIL Vk (cutA vis) ∧ hasIL Vm Xa ∧ cutA Xa = [] := by
  induction h with
  | nil => exact ⟨[], [], [], rfl, hasIL.nil, hasIL.nil, rfl⟩
  | @cons x a xs as hx hr ih =>
    obtain ⟨Vk, Vm, Xa, h1, h2, h3, h4⟩ := ih
    have keep : hasIL (x :: Vk) (a :: cutA as) := hasIL.cons hx h2
    match a, keep with
    | .d k u v, keep =>
      by_cases hg : (u.isGe && v.isGe) = true
      · refine ⟨[], x :: xs, .d k u v :: as, rfl, ?_, hasIL.cons hx hr, ?_⟩
        · simp only [cutA, hg, ite_true]; exact hasIL.nil
        · simp only [cutA, hg, ite_true]
      · refine ⟨x :: Vk, Vm, Xa, by simp [h1], ?_, h3, h4⟩
        simp only [cutA, hg, Bool.false_eq_true, ite_false]; exact keep
    | .M, keep => exact ⟨x :: Vk, Vm, Xa, by simp [h1], keep, h3, h4⟩
    | .Y _, keep => exact ⟨x :: Vk, Vm, Xa, by simp [h1], keep, h3, h4⟩
    | .I, keep => exact ⟨x :: Vk, Vm, Xa, by simp [h1], keep, h3, h4⟩

/-! ## The hypotheses on the hidden part

Refuted as intended (9 December 2026): the untrimmed run follows a single-counter (TM10-type) invariant only up to
visible event 62,083; at event 62,084 the hidden part restarts as a fresh small counter at the bottom of the tape, so
no such invariant discharges `deliver`, and whether `HidHyp` holds for any `Inv` is open (see the machine's README).

`Inv n H a b`: before visible event `n`, the hidden items `H` (below the visible ones) and the blocks `a`, `b` are as
the math proof says.  `Post n osH a1 b1`: the state just before event `n`'s special sweep, when the hidden part is the
passed digits `osH`.  `visAt n` is the abstract visible part at event `n` (the checked run), so `Inv` may depend on
anything computed from it (the remaining delivery total, the type of the previous special sweep).  `Inv` and `Post`
are parameters: any predicates with these closure properties will do. -/

structure HidHyp (bound : Nat) (visAt : Nat → List AIt) (Inv : Nat → List It → Nat → Nat → Prop)
    (Post : Nat → List (Nat × Nat) → Nat → Nat → Prop) : Prop where
  /-- At event `n`, the hidden part delivers `nextK ds` plain carries to the visible bottom digits `ds`, then the
  special sweep passes all of it.  Needed only for visible parts described by `visAt n`. -/
  deliver : ∀ n H a b top ds, Inv n H a b → hasIL (top ++ seg ds) (visAt n) → ffOK ds (nextK ds) = true →
    ∃ osH a1 b1, Reach (Kc (top ++ seg ds ++ H) a b)
      (Kc (top ++ seg (ff ds (nextK ds)) ++ (osH.map pd).reverse) (a1 + 1) (b1 + 1)) ∧ Post n osH a1 b1
  /-- After a carry type sweep. -/
  carry : ∀ n osH a1 b1, Post n osH a1 b1 → Inv (n + 1) (osH.map cd).reverse (a1 + 2) (b1 + 3)
  /-- After an overflow type sweep whose leftover value `tc` is at least `m`. -/
  over : ∀ n osH a1 b1 tc m, Post n osH a1 b1 → m ≤ tc →
    Inv (n + 1) ((bsh tc osH).1 ++ [.d true ((bsh tc osH).2 + 1) (a1 + 1)]) (b1 + 4) 1
  /-- After an overflow type sweep with an exact leftover value `tc`: the top hidden digit takes it, its other value
  is a hidden token (at least `bound`), and it becomes visible. -/
  visitor : ∀ n osH a1 b1 tc, Post n osH a1 b1 →
    ∃ v0 H0, bound ≤ v0 ∧ (bsh tc osH).1 ++ [.d true ((bsh tc osH).2 + 1) (a1 + 1)] = .d false tc v0 :: H0 ∧
      Inv (n + 1) H0 (b1 + 4) 1
  /-- `normalize` merges the last visible item into the hidden part. -/
  merge : ∀ n, MergeHyp (Inv n)
  /-- The cut hands the visible items from the first one with two abstract values on to the hidden part. -/
  cut : ∀ n H a b X Xa, Inv n H a b → hasIL X Xa → cutA Xa = [] → Inv n (X ++ H) a b

section
variable {bound : Nat} {visAt : Nat → List AIt} {Inv : Nat → List It → Nat → Nat → Prop}
  {Post : Nat → List (Nat × Nat) → Nat → Nat → Prop}

theorem visAfter_sound (hh : HidHyp bound visAt Inv Post) {n : Nat} {osH : List (Nat × Nat)} {a1 b1 : Nat}
    (hP : Post n osH a1 b1) {r : Res} {ra : ARes} (hr : OutRel osH a1 b1 r ra) :
    ∃ V2 H2 a2 b2, hasIL V2 (visAfter bound ra) ∧ Inv (n + 1) H2 a2 b2 ∧ Kc r.1 r.2.1 r.2.2 = Kc (V2 ++ H2) a2 b2 := by
  obtain ⟨va, k⟩ := ra
  cases k with
  | carry =>
    obtain ⟨V, rfl, hV⟩ := hr
    exact ⟨V, _, _, _, hV, hh.carry n osH a1 b1 hP, rfl⟩
  | over t =>
    obtain ⟨V, tc, rfl, hV, ht⟩ := hr
    unfold visAfter
    cases t with
    | ge m =>
      refine ⟨V, _, _, _, hV, hh.over n osH a1 b1 tc m hP ht, ?_⟩
      simp [List.append_assoc]
    | ex m =>
      simp only [AV.has] at ht; subst ht
      obtain ⟨v0, H0, hb, he, hI⟩ := hh.visitor n osH a1 b1 tc hP
      refine ⟨V ++ [.d false tc v0], H0, _, _, ?_, hI, ?_⟩
      · exact hasIL_append hV (hasIL.cons ⟨rfl, rfl, hb⟩ hasIL.nil)
      · simp only [List.append_assoc] at he ⊢; rw [he]; simp

/-! ## One visible event, and the run -/

theorem avstep_sim (hh : HidHyp bound visAt Inv Post) {n : Nat} {vis vis' : List AIt} (hn : visAt n = vis)
    (e : avstep bound vis = some vis') {V H : List It} {a b : Nat} (hV : hasIL V vis) (hI : Inv n H a b) :
    ∃ V' H' a' b', hasIL V' vis' ∧ Inv (n + 1) H' a' b' ∧ Reach (Kc (V ++ H) a b) (Kc (V' ++ H') a' b') := by
  unfold avstep at e
  simp only at e
  obtain ⟨hds, htop⟩ := splDA_sound (hasIL_reverse hV)
  have hV0 := bottom_eq V
  simp only [bottom] at hV0
  have hVn : hasIL ((splD V.reverse).2.reverse ++ seg (splD V.reverse).1) (visAt n) := by
    rw [hn, ← hV0]; exact hV
  generalize (splD V.reverse).1 = dsC at hds hV0 hVn
  generalize (splD V.reverse).2 = topR at htop hV0 hVn
  generalize (splDA vis.reverse).1 = ds at hds e
  generalize (splDA vis.reverse).2 = topRA at htop e
  cases em : nextKA ds with
  | none => simp [em] at e
  | some m =>
    simp only [em] at e
    have hm := nextKA_sound hds em
    split at e
    · rename_i eok
      have hok := ffOKA_sound _ _ hds m true eok
      cases es : step0A (topRA.reverse ++ segA (ffA ds m)) with
      | none => simp [es] at e
      | some ra =>
        simp only [es, Option.map_eq_some_iff] at e
        obtain ⟨vis3, en, rfl⟩ := e
        rw [← hm] at hok
        obtain ⟨osH, a1, b1, hR1, hP⟩ := hh.deliver n H a b topR.reverse dsC hI hVn hok
        rw [hm] at hR1
        have hV1 : hasIL (topR.reverse ++ seg (ff dsC m)) (topRA.reverse ++ segA (ffA ds m)) :=
          hasIL_append (hasIL_reverse htop) (segA_sound (ffA_sound _ _ hds m))
        obtain ⟨r, hr, hout⟩ := step0A_sound osH hV1 a1 b1 es
        have hR2 := step0_sound _ a1 b1 r hr
        obtain ⟨V2, H2, a2, b2, hV2, hI2, hK2⟩ := visAfter_sound hh hP hout
        obtain ⟨V3, H3, a3, hV3, hI3, hK3⟩ := normA_sound (hh.merge (n + 1)) _ en hV2 hI2
        obtain ⟨Vk, Vm, Xa, rfl, hk, hm', hc⟩ := cutA_sound hV3
        refine ⟨Vk, Vm ++ H3, a3, b2, hk, hh.cut (n + 1) H3 a3 b2 Vm Xa hI3 hm' hc, ?_⟩
        rw [hV0, List.append_assoc] at *
        have := (hR1.trans (by simpa [List.append_assoc] using hR2))
        rw [hK2, hK3] at this
        simpa [List.append_assoc] using this
    · simp at e

/-- A run of `k` events from event `n`, where `visAt` follows the abstract run. -/
theorem avrun_sim (hh : HidHyp bound visAt Inv Post) (k : Nat) {n : Nat} {vis vis' : List AIt}
    (hvis : ∀ j w, j ≤ k → avrun bound j vis = some w → visAt (n + j) = w)
    (e : avrun bound k vis = some vis') {V H : List It} {a b : Nat} (hV : hasIL V vis) (hI : Inv n H a b) :
    ∃ V' H' a' b', hasIL V' vis' ∧ Inv (n + k) H' a' b' ∧ Reach (Kc (V ++ H) a b) (Kc (V' ++ H') a' b') := by
  induction k generalizing n vis V H a b with
  | zero =>
    simp only [avrun, Option.some.injEq] at e; subst e
    exact ⟨V, H, a, b, hV, hI, Reach.refl _⟩
  | succ k ih =>
    simp only [avrun] at e
    cases e1 : avstep bound vis with
    | none => simp [e1] at e
    | some vis1 =>
      simp only [e1, Option.bind_some] at e
      have h0 : visAt n = vis := hvis 0 vis (Nat.zero_le _) rfl
      obtain ⟨V1, H1, a1, b1, h1, h2, h3⟩ := avstep_sim hh h0 e1 hV hI
      have hvis' : ∀ j w, j ≤ k → avrun bound j vis1 = some w → visAt (n + 1 + j) = w := by
        intro j w hj hw
        have := hvis (j + 1) w (by omega) (by simp only [avrun, e1, Option.bind_some]; exact hw)
        rw [← this]; congr 1; omega
      obtain ⟨V', H', a', b', h4, h5, h6⟩ := ih hvis' e h1 h2
      refine ⟨V', H', a', b', h4, ?_, h3.trans h6⟩
      rw [show n + (k + 1) = n + 1 + k by omega]; exact h5

end

end H83065
