import ARun
import Early

/-!
# The machine halts, given the hidden-part hypotheses

From the blank tape to checkpoint 5000 (`reach5000`), the first 36 items are the visible part and the rest the
hidden part.  The abstract visible run (`avrun`, bound 2^28 on hidden tokens) then reaches event 4,468,397 (checked
with `native_decide`), where the visible part ends in `d1(1, 0) M` and bottom digits.  Two more events finish it: the
WM-to-zero rule (`r_wmz`: `M` below `d1(1, 0)` becomes `I`) and the halt on `I` (`r_haltI`).

The hidden part is described by any predicates `Inv` and `Post` with the closure properties of `HidHyp`; they are the
open part of the math proof (the deep fuel). The real run breaks the intended invariant at event 62,084
(the hidden part restarts as a fresh counter), so this theorem is not known to lead to a proof.
-/

namespace H83065

open TM

def toA : It → AIt
  | .d k u v => .d k (.ex u) (.ex v)
  | .M => .M
  | .Y n => .Y n
  | .I => .I

theorem hasIL_toA (l : List It) : hasIL l (l.map toA) := by
  induction l with
  | nil => exact hasIL.nil
  | cons x xs ih => refine hasIL.cons ?_ ih; cases x <;> simp [toA, hasI, AV.has]

/-- The visible part at checkpoint 5000: the items above the cut item `c`. -/
def vis0 : List AIt := (its5000.take 36).map toA

/-- The visible part at event 4,468,397 (from checkpoint 5000). -/
def visF : List AIt :=
  [.d true (.ex 1) (.ex 1),
   .d false (.ex 0) (.ex 111),
   .d true (.ex 1) (.ex 342),
   .d false (.ex 0) (.ex 117),
   .d true (.ex 1) (.ex 5152),
   .d true (.ex 1002) (.ex 3528),
   .d false (.ex 1749) (.ex 8622),
   .d false (.ex 429) (.ex 8512),
   .d false (.ex 90) (.ex 27268),
   .d false (.ex 182) (.ex 9037),
   .d false (.ex 0) (.ex 101163),
   .d true (.ex 39968) (.ex 89180),
   .d false (.ex 47169) (.ex 219320),
   .d true (.ex 28806) (.ex 1019244),
   .d true (.ex 590091) (.ex 736995),
   .d true (.ex 721434) (.ex 967108),
   .d true (.ex 1) (.ex 0),
   .M,
   .d false (.ex 2816109) (.ex 84828),
   .d false (.ex 9303169) (.ex 24659560),
   .d false (.ex 1117553) (.ex 11873605),
   .d false (.ex 4332259) (.ex 155867784),
   .d false (.ex 10761671) (.ex 754234646),
   .d false (.ex 8940431) (.ex 787049021),
   .d false (.ex 84989727) (.ex 2110968956),
   .d false (.ex 35761727) (.ex 12006566136),
   .d false (.ex 205741183) (.ge 268435456)]

/-! ## Facts about the last events, checked by evaluation -/

theorem avrunF : avrun (2 ^ 28) 4468397 vis0 = some visF := by native_decide

def PA : List AIt := ((splDA visF.reverse).2.reverse).dropLast.dropLast

def osVF : List (AV × AV) := ((splA (segA (ffA (splDA visF.reverse).1 511)).reverse).getD ([], [])).1

def vis2 : List AIt := PA ++ [.I, .d true (.ex 1) (.ex 0)] ++ (osVF.map cdA).reverse

def vis2n : List AIt := (normA (vis2.length + 3) vis2).getD []

def vis3 : List AIt := cutA vis2n

def osV3 : List (AV × AV) := ((splA (segA (ffA (splDA vis3.reverse).1 511)).reverse).getD ([], [])).1

theorem fin_facts :
    nextKA (splDA visF.reverse).1 = some 511 ∧ ffOKA (splDA visF.reverse).1 511 = some true ∧
    splA (segA (ffA (splDA visF.reverse).1 511)).reverse = some (osVF, []) ∧
    (splDA visF.reverse).2.reverse = PA ++ [.d true (.ex 1) (.ex 0), .M] ∧
    PA = PA.dropLast ++ [.d true (.ex 721434) (.ex 967108)] ∧
    normA (vis2.length + 3) vis2 = some vis2n ∧
    nextKA (splDA vis3.reverse).1 = some 511 ∧ ffOKA (splDA vis3.reverse).1 511 = some true ∧
    splA (segA (ffA (splDA vis3.reverse).1 511)).reverse = some (osV3, []) ∧
    (splDA vis3.reverse).2.reverse = PA ++ [.I] := by
  native_decide

/-- The abstract visible part at each event: the checked run, then the event after the WM-to-zero rule. -/
def visAt (n : Nat) : List AIt := if n ≤ 4468397 then (avrun (2 ^ 28) n vis0).getD [] else vis3

/-! ## Lemmas for the last events -/

theorem hasIL_append_inv {X : List It} {as bs : List AIt} (h : hasIL X (as ++ bs)) :
    ∃ X1 X2, X = X1 ++ X2 ∧ hasIL X1 as ∧ hasIL X2 bs := by
  induction as generalizing X with
  | nil => exact ⟨[], X, rfl, hasIL.nil, h⟩
  | cons a as ih =>
    cases h with
    | cons hx hr =>
      obtain ⟨X1, X2, rfl, h1, h2⟩ := ih hr
      exact ⟨_ :: X1, X2, rfl, hasIL.cons hx h1, h2⟩

theorem ends_one {P : List It} {PA0 : List AIt} {u v : Nat} (h : hasIL P (PA0 ++ [.d true (.ex u) (.ex (v + 1))])) :
    ∃ PP, enc P blank = cons true PP := by
  obtain ⟨P0, X2, rfl, -, h2⟩ := hasIL_append_inv h
  match X2, h2 with
  | [.d k u' v'], .cons hx .nil =>
    obtain ⟨hk, hu, hv⟩ := hx
    simp only [AV.has] at hu hv; subst hk hu hv
    refine ⟨rep v [false, true] (cons false (rep u' [false, true] (enc P0 blank))), ?_⟩
    rw [enc_append]; simp only [enc]
    exact iw_ends1 (.d true u' (v + 1)) _ rfl _

theorem halts_of_reach {c c' : Config} (h : Reach c c') (hs : TM.Halts trans c') : TM.Halts trans c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, c'', hm, hh⟩ := hs
  exact ⟨n + m, c'', steps_seq H83065.trans hn hm, hh⟩

/-- Arrivals, then a special sweep that passes the hidden part and the visible bottom digits. -/
theorem deliver_pass {bound : Nat} {visAt : Nat → List AIt} {Inv : Nat → List It → Nat → Nat → Prop}
    {Post : Nat → List (Nat × Nat) → Nat → Nat → Prop}
    (hh : HidHyp bound visAt Inv Post) {n : Nat} {vis : List AIt} (hn : visAt n = vis) {m : Nat} {osVA : List (AV × AV)}
    (em : nextKA (splDA vis.reverse).1 = some m) (eok : ffOKA (splDA vis.reverse).1 m = some true)
    (es : splA (segA (ffA (splDA vis.reverse).1 m)).reverse = some (osVA, []))
    {V H : List It} {a b : Nat} (hV : hasIL V vis) (hI : Inv n H a b) :
    ∃ topC osV osH a1 b1, hasIL topC (splDA vis.reverse).2.reverse ∧ hasOL osV osVA ∧ Post n osH a1 b1 ∧
      Reach (Kc (V ++ H) a b) (Kc (topC ++ ((osH ++ osV).map pd).reverse) (a1 + 1) (b1 + 1)) := by
  obtain ⟨hds, htop⟩ := splDA_sound (hasIL_reverse hV)
  have hV0 := bottom_eq V
  simp only [bottom] at hV0
  have hVn : hasIL ((splD V.reverse).2.reverse ++ seg (splD V.reverse).1) (visAt n) := by
    rw [hn, ← hV0]; exact hV
  generalize (splD V.reverse).1 = dsC at hds hV0 hVn
  generalize (splD V.reverse).2 = topR at htop hV0 hVn
  generalize (splDA vis.reverse).1 = ds at hds em eok es
  generalize (splDA vis.reverse).2 = topRA at htop ⊢
  have hm := nextKA_sound hds em
  have hok := ffOKA_sound _ _ hds m true eok
  rw [← hm] at hok
  obtain ⟨osH, a1, b1, hR, hP⟩ := hh.deliver n H a b topR.reverse dsC hI hVn hok
  rw [hm] at hR
  have hX : hasIL (seg (ff dsC m)).reverse (segA (ffA ds m)).reverse :=
    hasIL_reverse (segA_sound (ffA_sound _ _ hds m))
  obtain ⟨h1, h2⟩ := splA_sound hX es
  have hsplit := items_split (seg (ff dsC m))
  generalize (spl (seg (ff dsC m)).reverse).1 = osV at h1 hsplit
  generalize (spl (seg (ff dsC m)).reverse).2 = rest at h2 hsplit
  cases h2
  refine ⟨topR.reverse, osV, osH, a1, b1, hasIL_reverse htop, h1, hP, ?_⟩
  rw [hV0]
  rw [hsplit] at hR
  simpa [List.append_assoc] using hR

/-! ## The theorem -/

/-- The machine halts from the blank tape, if the hidden part at checkpoint 5000 (the items from the cut item `c`
down) satisfies an invariant with the closure properties of `HidHyp` (bound 2^28 on hidden tokens). -/
theorem halts_of_hidHyp {Inv : Nat → List It → Nat → Nat → Prop} {Post : Nat → List (Nat × Nat) → Nat → Nat → Prop}
    (hh : HidHyp (2 ^ 28) visAt Inv Post) (h0 : Inv 0 (its5000.drop 36) a5000 b5000) : TM.Halts trans init := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := fin_facts
  -- checkpoint 5000, then the visible run
  have hR0 : Reach init (Kc ((its5000.take 36) ++ its5000.drop 36) a5000 b5000) := by
    rw [List.take_append_drop]; exact reach5000
  have hvis : ∀ j w, j ≤ 4468397 → avrun (2 ^ 28) j vis0 = some w → visAt (0 + j) = w := by
    intro j w hj hw; simp [visAt, hj, hw]
  have hNF : visAt 4468397 = visF := by simp only [visAt, Nat.le_refl, ite_true, avrunF]; rfl
  have hN3 : visAt (4468397 + 1) = vis3 := by simp [visAt]
  obtain ⟨V1, H1, a1, b1, hV1, hI1, hR1⟩ := avrun_sim hh 4468397 hvis avrunF (hasIL_toA _) h0
  simp only [Nat.zero_add] at hI1
  -- event 4,468,397: arrivals, then M below d1(1, 0) becomes I
  obtain ⟨topC, osV, osH, a2, b2, htop, hosV, hP2, hR2⟩ := deliver_pass hh hNF f1 f2 f3 hV1 hI1
  rw [f4] at htop
  obtain ⟨P, X2, rfl, hPA, hX2⟩ := hasIL_append_inv htop
  match X2, hX2 with
  | [.d k u v, .M], .cons hx (.cons _ .nil) =>
    obtain ⟨hk, hu, hv⟩ := hx
    simp only [AV.has] at hu hv; subst hk hu hv
    obtain ⟨PP, hPP⟩ := ends_one (u := 721434) (v := 967107) (f5 ▸ hPA)
    have hR3 := r_wmz P PP hPP (osH ++ osV) a2 b2
    have hI3 := hh.carry _ osH a2 b2 hP2
    have hV3 : hasIL (P ++ [.I, .d true 1 0] ++ (osV.map cd).reverse) vis2 :=
      hasIL_append (hasIL_append hPA (hasIL.cons trivial (hasIL.cons ⟨rfl, rfl, rfl⟩ hasIL.nil)))
        (hasIL_reverse (cdA_sound hosV))
    have e3 : Kc (P ++ [.I, .d true 1 0] ++ ((osH ++ osV).map cd).reverse) (a2 + 2) (b2 + 3)
        = Kc ((P ++ [.I, .d true 1 0] ++ (osV.map cd).reverse) ++ (osH.map cd).reverse) (a2 + 2) (b2 + 3) := by
      simp [List.append_assoc]
    rw [e3] at hR3
    -- normalize and cut
    obtain ⟨V4, H4, a4, hV4, hI4, hK4⟩ := normA_sound (hh.merge _) _ f6 hV3 hI3
    obtain ⟨Vk, Vm, Xa, rfl, hk, hm, hc⟩ := cutA_sound hV4
    have hI5 := hh.cut _ H4 a4 (b2 + 3) Vm Xa hI4 hm hc
    -- the next event: arrivals, then the halt on I
    obtain ⟨topC', osV', osH', a5, b5, htop', -, -, hR5⟩ := deliver_pass hh hN3 f7 f8 f9 hk hI5
    rw [f10] at htop'
    obtain ⟨P', X2', rfl, hPA', hX2'⟩ := hasIL_append_inv htop'
    match X2', hX2' with
    | [.I], .cons _ .nil =>
      obtain ⟨PP', hPP'⟩ := ends_one (u := 721434) (v := 967107) (f5 ▸ hPA')
      have hH := r_haltI P' PP' hPP' (osH' ++ osV') a5 b5
      refine halts_of_reach hR0 (halts_of_reach hR1 (halts_of_reach hR2 (halts_of_reach hR3 ?_)))
      rw [hK4, List.append_assoc]
      exact halts_of_reach hR5 hH

end H83065
