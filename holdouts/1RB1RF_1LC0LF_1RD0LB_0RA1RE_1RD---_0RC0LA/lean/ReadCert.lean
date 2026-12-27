import GroupPot

/-!
# Enough potential means that the old tape is used up before the next overflow

`GroupPot.lean` bounds how fast the potential of a group list falls.  Here the reading of the old tape is followed with
only two things known about the groups: a lower bound `v` of the potential, and whether the front group is `p.1`
(`fr`: 0 not known, 1 it is not, `p ≥ 2` it is `p.1`, and then `v` bounds the potential of the groups behind it).

* `cert n fr y v` reads the old tape `y` for at most `n` passes, taking every pass that `fr` allows, and checks that the
  bound stays at least 1 wherever a carry goes through the groups, until `y` is used up (`usd`: `0101...` then blank).
* `cert_run`: if it holds, the old tape is used up at the next overflow, whatever the groups are.
* `never_halt_A_cert`, `never_halt_E_cert`: if after every overflow whose old tape was used up the certificate holds for
  the new old tape at some pass before the next overflow (`El`), none of the four machines halts.  Walls, their
  distance to digits and clusters play no part.

The groups stay in a finite set `cl` (`core_gc`), so no condition on the run is left except the certificate.
-/

namespace U89727.ReadCert

open TM U89727 GroupPot

/-! ## A closed set of groups -/

def cl (g : Grp) : Bool := inT g && (decide (g.1 ≤ 7) || (g.1 == 8 && decide (2 ≤ g.2)) || (g.1 == 9 && g.2 == 3))

theorem cl_inT {g : Grp} (h : cl g = true) : inT g = true := by
  simp only [cl, Bool.and_eq_true] at h; exact h.1

theorem cl_two {g : Grp} (h : cl g = true) : 2 ≤ g.1 := by
  have := cl_inT h; simp only [inT, Bool.and_eq_true, decide_eq_true_eq] at this; omega

/-- A list of groups of `cl` that ends with a far group. -/
def gc : List Grp → Bool
  | [] => false
  | g :: t => if t.isEmpty then isFar g else cl g && gc t

theorem gc_cases {g : Grp} {t : List Grp} (h : gc (g :: t) = true) :
    (t = [] ∧ isFar g = true) ∨ (cl g = true ∧ gc t = true) := by
  cases t with
  | nil => exact Or.inl ⟨rfl, by simpa [gc] using h⟩
  | cons x t =>
    simp only [gc, List.isEmpty_cons, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
    exact Or.inr h

theorem gc_good : ∀ {l : List Grp}, gc l = true → GroupPot.Good l
  | [], h => by simp [gc] at h
  | [g], h => by simp only [gc, List.isEmpty_nil, ite_true] at h; exact h
  | g :: x :: t, h => by
    rcases gc_cases h with ⟨h, -⟩ | ⟨h1, h2⟩
    · cases h
    · exact ⟨cl_inT h1, gc_good h2⟩

theorem gc_append : ∀ {a t : List Grp}, a.all cl = true → gc t = true → gc (a ++ t) = true
  | [], _, _, h => h
  | g :: a, t, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have ih := gc_append ha.2 h
    have hne : (a ++ t).isEmpty = false := by
      cases h0 : a ++ t with
      | nil => rw [h0] at ih; simp [gc] at ih
      | cons _ _ => rfl
    simp only [List.cons_append, gc, hne, Bool.false_eq_true, ite_false, ha.1, ih, Bool.and_self]

def okCl (g : Grp) : Bool :=
  !cl g || if isPass g then (Rs g).all cl && (List.range 6).all fun P => (MRs g (P + 3)).all cl
    else !(decide (4 ≤ g.2) && g.2 % 3 == 1) || (cturn g).all cl

theorem all_cl : table.all okCl = true := by decide +kernel
theorem all_far_cl : ((List.range 11).all fun q => !isPass (1, q + 2) || gc (MRs (1, q + 2) 1)) = true := by decide +kernel

/-- **A pass keeps the groups in the closed set.** -/
theorem core_gc : ∀ (gs o : List Grp), gc gs = true → core gs = some o → gc o = true
  | [], _, h, _ => by simp [gc] at h
  | g :: t, o, hG, h => by
    rcases gc_cases hG with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · obtain ⟨p, q⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hq⟩, hq'⟩ := hf
      by_cases hp : isPass (1, q) = true
      · rcases core_split _ _ _ hp h with ⟨o', ho, -⟩ | ⟨-, rfl⟩ | ⟨p, r, hh, -⟩
        · simp [core, turn, splitLast] at ho
        · have := List.all_eq_true.mp all_far_cl (q - 2) (List.mem_range.mpr (by omega))
          rw [show q - 2 + 2 = q by omega, hp] at this
          simpa using this
        · cases hh
      · have hp' : isPass (1, q) = false := by simpa using hp
        simp [core, hp', turn] at h
    · have hc := List.all_eq_true.mp all_cl g (mem_table (cl_inT hT))
      by_cases hp : isPass g = true
      · simp only [okCl, hT, hp, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true] at hc
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · exact gc_append hc.1 (core_gc t o' hGt ho)
        · simp [gc] at hGt
        · rcases gc_cases hGt with ⟨-, hf⟩ | ⟨h2, h3⟩
          · simp [isFar] at hf
          · have hp7 : p ≤ 7 := by simp [cl] at h2; omega
            have := List.all_eq_true.mp hc.2 (p - 2) (List.mem_range.mpr (by omega))
            rw [show p - 2 + 3 = p + 1 by omega] at this
            exact gc_append this h3
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        simp only [okCl, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false] at hc
        exact gc_append hc hGt

/-- A `p.1` in front of the result of a pass is `2.1`. -/
def Fr2 (gs : List Grp) : Prop := ∀ p r, gs = (p, 1) :: r → p = 2

theorem fr2_rep (n p q : Nat) (h : p = 2 ∨ q ≠ 1) (r : List Grp) :
    Fr2 (List.replicate n (2, 1) ++ [(p, q)] ++ r) := by
  intro p' r' h'
  cases n with
  | zero => simp only [List.replicate_zero, List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h'; omega
  | succ n => simp only [List.replicate_succ, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h'; exact h'.1.1.symm

theorem fr2_Rs (g : Grp) (r : List Grp) : Fr2 (Rs g ++ r) := by
  unfold Rs; split <;> exact fr2_rep _ _ _ (Or.inl rfl) _

theorem fr2_MRs (g : Grp) (P : Nat) (r : List Grp) (h : 1 ≤ g.1) : Fr2 (MRs g P ++ r) := by
  unfold MRs; split <;> exact fr2_rep _ _ _ (Or.inr (by omega)) _

theorem core_fr2 {gs o : List Grp} (h : core gs = some o) : Fr2 o := by
  cases gs with
  | nil => simp [core, turn, splitLast] at h
  | cons g t =>
    by_cases hp : isPass g = true
    · have h1 : 1 ≤ g.1 := by simp only [isPass, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1
      rcases core_split _ _ _ hp h with ⟨o', -, rfl⟩ | ⟨-, rfl⟩ | ⟨p, r, -, -, rfl⟩
      · exact fr2_Rs _ _
      · have := fr2_MRs g 1 [] h1; rwa [List.append_nil] at this
      · exact fr2_MRs _ _ _ h1
    · obtain ⟨rfl, -, -⟩ := core_nonpass (by simpa using hp) h
      exact fr2_rep _ _ _ (Or.inr (by decide)) _

/-! ## Used-up tapes -/

/-- The old tape is used up: `0101 0101 ...`, then blank. -/
def usd : List Bool → Bool
  | false :: true :: false :: true :: w => usd w
  | w => w.all (· == false)

theorem usd_tk : ∀ n (y : List Bool), y.length ≤ n → usd y = true → tk y = true := by
  intro n
  induction n with
  | zero => intro y hy _; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hy)]; rfl
  | succ n ih =>
    intro y hy h
    unfold usd at h
    split at h
    · rw [tk_0101]; exact ih _ (by simp at hy; omega) h
    · exact tk_allfalse _ h

theorem usd_K {y : List Bool} (h : usd y = true) : K y := tk_app_zeros y (usd_tk _ y (Nat.le_refl _) h) 4

def zs (n : Nat) : List Bool := List.replicate n false

theorem usd_form : ∀ n (y : List Bool), y.length ≤ n → usd y = true →
    ∃ m k, pad y = false :: (repw m [true, false] ++ zs k) := by
  have hz : ∀ y : List Bool, y.all (· == false) = true → ∃ m k, pad y = false :: (repw m [true, false] ++ zs k) := by
    intro y h
    have e : y = List.replicate y.length false := List.eq_replicate_iff.2 ⟨rfl, fun b hb => by
      simpa using List.all_eq_true.1 h b hb⟩
    refine ⟨0, y.length + 3, ?_⟩
    show pad y = false :: (repw 0 _ ++ List.replicate (y.length + 3) false)
    rw [pad, show [false, false, false, false] = List.replicate 4 false from rfl]
    conv => lhs; rw [e]
    rw [List.replicate_append_replicate]
    rfl
  intro n
  induction n with
  | zero => intro y hy h; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hy)]; exact hz [] rfl
  | succ n ih =>
    intro y hy h
    unfold usd at h
    split at h
    · rename_i w
      obtain ⟨m, k, e⟩ := ih w (by simp at hy; omega) h
      refine ⟨m + 2, k, ?_⟩
      simp only [pad] at e
      simp only [pad, List.cons_append, e, repw_cons, List.nil_append]
    · exact hz _ h

theorem scan_10s (p : Nat) (acc : List Grp) (w : List Bool) : ∀ m q, scan p q acc (repw m [true, false] ++ w) = scan p (q + m) acc w
  | 0, q => rfl
  | m + 1, q => by
    rw [repw_cons, List.append_assoc]
    simp only [List.cons_append, List.nil_append, scan]
    rw [scan_10s p acc w m (q + 1), show q + 1 + m = q + (m + 1) by omega]

/-! ## One pass without an overflow -/

theorem spass_split (f f' : XF) (h : spass f = some f') (hn : ¬ Ovf f) :
    (∃ o, core f.gs = some o ∧ scanC o f.y = some f') ∨
      (core f.gs = none ∧ (f.gs = [] ∧ scanE 1 [] f.y = some f' ∨
        ∃ p r, 2 ≤ p ∧ f.gs = (p, 1) :: r ∧ scanE (p + 1) r f.y = some f')) := by
  unfold spass at h
  split at h
  · rename_i o ho; exact Or.inl ⟨o, ho, h⟩
  · rename_i hc
    refine Or.inr ⟨hc, ?_⟩
    split at h
    · rename_i P r hpre ht
      have hd : f.gs.dropWhile isPass = f.gs := by
        have := List.takeWhile_append_dropWhile (p := isPass) (l := f.gs)
        rwa [hpre, List.nil_append] at this
      rw [hd] at ht
      rcases turn_inr ht with ⟨h1, rfl, rfl⟩ | ⟨p, h1, hp, rfl⟩
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨p, r, hp, h1, h⟩
    · rename_i hnot
      unfold xpass at h
      rw [hc] at h
      simp only at h
      split at h
      · rename_i P r h1 h2; exact absurd h2 (hnot P r h1)
      · rename_i q _ h3; exact absurd ⟨q, h3⟩ hn
      · cases h

theorem usd_scanC {o : List Grp} {y : List Bool} {f' : XF} (hu : usd y = true) (h : scanC o y = some f') : usd f'.y = true := by
  obtain ⟨m, k, e⟩ := usd_form _ y (Nat.le_refl _) hu
  simp only [scanC, e, scan_10s, zs, scan_zeros, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  simp only [Option.some.injEq] at hr
  subst hr
  split <;> rfl

theorem usd_scanE {P : Nat} {o : List Grp} {y : List Bool} {f' : XF} (hu : usd y = true) (h : scanE P o y = some f') :
    usd f'.y = true := by
  obtain ⟨m, k, e⟩ := usd_form _ y (Nat.le_refl _) hu
  simp only [scanE] at h
  split at h
  · simp only [e, scan_10s, zs, scan_zeros, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    simp only [Option.some.injEq] at hr
    subst hr
    rw [ite_eq_right (by omega)]; rfl
  · cases h

/-- Once used up, the old tape stays used up until an overflow. -/
theorem usd_step (f f' : XF) (hu : usd f.y = true) (hn : ¬ Ovf f) (h : spass f = some f') : usd f'.y = true := by
  rcases spass_split f f' h hn with ⟨o, -, h⟩ | ⟨-, ⟨-, h⟩ | ⟨p, r, -, -, h⟩⟩
  · exact usd_scanC hu h
  · exact usd_scanE hu h
  · exact usd_scanE hu h

/-! ## The certificate -/

/-- Potential at least `w` behind the groups `a` gives this much with them. -/
def vl (a : List Grp) (w : Int) : Int := 2 ^ (lin a).1 * w + (lin a).2

/-- What is known after the groups `acc` are read in front of groups with potential at least `w`. -/
def nxt : List Grp → Int → Nat × Int
  | [], w => (0, w)
  | g :: a, w => if g.2 = 1 then (g.1, vl a w) else (1, vl (g :: a) w)

def cert : Nat → Nat → List Bool → Int → Bool
  | 0, _, y, _ => usd y
  | n + 1, fr, y, v => usd y || match pad y with
    | false :: t =>
      (decide (2 ≤ fr) || (decide (1 ≤ v) && match scan 2 0 [] t with
        | some (acc, y') => acc.all cl && cert n (nxt acc (v - 1)).1 y' (nxt acc (v - 1)).2
        | none => false)) &&
      (fr == 1 || match scan (if fr = 0 then 3 else fr + 1) 2 [] t with
        | some (acc, y') => !acc.isEmpty && acc.all cl &&
            cert n (nxt acc (if fr = 0 then v / 2 else v)).1 y' (nxt acc (if fr = 0 then v / 2 else v)).2
        | none => false)
    | _ => false

/-- What `fr` and `v` say about the groups. -/
def Mt (fr : Nat) (gs : List Grp) (v : Int) : Prop :=
  (fr = 0 ∧ gc gs = true ∧ Fr2 gs ∧ v ≤ pot gs) ∨ (fr = 1 ∧ gc gs = true ∧ (∀ p r, gs ≠ (p, 1) :: r) ∧ v ≤ pot gs) ∨
    (2 ≤ fr ∧ ∃ t, gs = (fr, 1) :: t ∧ gc t = true ∧ v ≤ pot t)

theorem vl_le {a t : List Grp} {w : Int} (ha : a.all cl = true) (h : w ≤ pot t) : vl a w ≤ pot (a ++ t) := by
  rw [pot_append a t (fun g hg => by have := cl_two (List.all_eq_true.mp ha g hg); omega)]
  have := mul_mono (pow_pos' (lin a).1) h
  simp only [vl]; omega

theorem mt_nxt {acc o : List Grp} {w : Int} (ha : acc.all cl = true) (ho : gc o = true) (hw : w ≤ pot o)
    (h0 : acc = [] → Fr2 o) : Mt (nxt acc w).1 (acc ++ o) (nxt acc w).2 := by
  cases acc with
  | nil => exact Or.inl ⟨rfl, ho, h0 rfl, hw⟩
  | cons g a =>
    have ha' := ha
    simp only [List.all_cons, Bool.and_eq_true] at ha'
    simp only [nxt]
    split
    · rename_i hq
      exact Or.inr (Or.inr ⟨cl_two ha'.1, a ++ o, by rw [← hq]; rfl, gc_append ha'.2 ho, vl_le ha'.2 hw⟩)
    · rename_i hq
      refine Or.inr (Or.inl ⟨rfl, gc_append ha ho, ?_, vl_le ha hw⟩)
      intro p r h
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1] at hq; exact hq rfl

theorem cert_novf (n fr : Nat) (f : XF) (v : Int) (hM : Mt fr f.gs v) (hc : cert (n + 1) fr f.y v = true)
    (hu : usd f.y = false) : ¬ Ovf f := by
  simp only [cert, hu, Bool.false_or] at hc
  split at hc
  case h_2 => cases hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hC, -⟩ := hc
  rcases hM with ⟨h0, hg, -, hv⟩ | ⟨h0, hg, -, hv⟩ | ⟨h0, t', hg, -, -⟩
  · exact no_ovf f (gc_good hg) (by omega)
  · exact no_ovf f (gc_good hg) (by omega)
  · rintro ⟨q, hq⟩
    rw [hg, List.dropWhile_cons, show isPass (fr, 1) = false by simp [isPass]] at hq
    simp only [Bool.false_eq_true, ite_false, List.cons.injEq, Prod.mk.injEq] at hq
    omega

/-- **One pass of the certificate.** -/
theorem cert_step (n fr : Nat) (f f' : XF) (v : Int) (hM : Mt fr f.gs v) (hc : cert (n + 1) fr f.y v = true)
    (hu : usd f.y = false) (h : spass f = some f') :
    ∃ fr' v', Mt fr' f'.gs v' ∧ cert n fr' f'.y v' = true := by
  have hn := cert_novf n fr f v hM hc hu
  simp only [cert, hu, Bool.false_or] at hc
  split at hc
  case h_2 => cases hc
  rename_i t ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hC, hE⟩ := hc
  rcases spass_split f f' h hn with ⟨o, ho, h⟩ | ⟨-, ⟨h0, -⟩ | ⟨p, r, hp, hgs, h⟩⟩
  · -- the carry turns inside the groups
    have hM' : fr < 2 ∧ gc f.gs = true ∧ v ≤ pot f.gs := by
      rcases hM with ⟨h0, hg, -, hv⟩ | ⟨h0, hg, -, hv⟩ | ⟨h0, t', hg, -, -⟩
      · exact ⟨by omega, hg, hv⟩
      · exact ⟨by omega, hg, hv⟩
      · rw [hg] at ho
        have := core_nonpass (g := (fr, 1)) (by simp [isPass]) ho
        simp at this
    obtain ⟨hv1, hC⟩ := hC.resolve_left (by omega)
    simp only [scanC, ht, Option.map_eq_some_iff] at h
    obtain ⟨⟨acc, y'⟩, hs, rfl⟩ := h
    rw [hs] at hC
    simp only [Bool.and_eq_true] at hC
    have hpot := pot_core f.gs o (gc_good hM'.2.1) (by omega) ho
    exact ⟨_, _, mt_nxt hC.1 (core_gc _ _ hM'.2.1 ho) (by omega) (fun _ => core_fr2 ho), hC.2⟩
  · rw [h0] at hM
    simp [Mt, gc] at hM
  · -- the front group turns it
    have hM' : fr ≠ 1 ∧ p + 1 = (if fr = 0 then 3 else fr + 1) ∧ gc r = true ∧ (if fr = 0 then v / 2 else v) ≤ pot r := by
      rcases hM with ⟨rfl, hg, h2, hv⟩ | ⟨h0, -, h2, -⟩ | ⟨h0, t', hg, hg', hv⟩
      · obtain rfl := h2 _ _ hgs
        rw [hgs] at hg hv
        have hr : gc r = true := by
          rcases gc_cases hg with ⟨-, hf⟩ | ⟨-, h⟩
          · simp [isFar] at hf
          · exact h
        have hv : v ≤ 2 ^ 1 * pot r + 1 := hv
        exact ⟨by decide, rfl, hr, by simp only [ite_true]; omega⟩
      · exact absurd hgs (h2 _ _)
      · rw [hg] at hgs
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hgs
        obtain ⟨rfl, rfl⟩ := hgs
        exact ⟨by omega, by rw [ite_eq_right (by omega)], hg', by rw [ite_eq_right (by omega)]; exact hv⟩
    obtain ⟨hf1, hP, hr, hw⟩ := hM'
    have hE := hE.resolve_left hf1
    simp only [scanE, ht] at h
    rw [ite_eq_left (by omega), Option.map_eq_some_iff] at h
    obtain ⟨⟨acc, y'⟩, hs, rfl⟩ := h
    rw [← hP, hs] at hE
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hE
    exact ⟨_, _, mt_nxt hE.1.2 hr hw (fun h => absurd h hE.1.1), hE.2⟩

/-- In an epoch: the old tape is used up, or the certificate holds. -/
def Ep (f : XF) : Prop := usd f.y = true ∨ ∃ n fr v, Mt fr f.gs v ∧ cert n fr f.y v = true

theorem ep_ovf (f : XF) (h : Ep f) (ho : Ovf f) : usd f.y = true := by
  rcases h with h | ⟨n, fr, v, hM, hc⟩
  · exact h
  · cases hu : usd f.y with
    | true => rfl
    | false =>
      cases n with
      | zero => simp only [cert, hu] at hc; exact hc
      | succ n => exact absurd ho (cert_novf n fr f v hM hc hu)

theorem ep_step (f f' : XF) (h : Ep f) (hn : ¬ Ovf f) (hs : spass f = some f') : Ep f' := by
  rcases h with h | ⟨n, fr, v, hM, hc⟩
  · exact Or.inl (usd_step f f' h hn hs)
  · cases hu : usd f.y with
    | true => exact Or.inl (usd_step f f' hu hn hs)
    | false =>
      cases n with
      | zero => simp only [cert, hu] at hc; cases hc
      | succ n =>
        obtain ⟨fr', v', h1, h2⟩ := cert_step n fr f f' v hM hc hu hs
        exact Or.inr ⟨n, fr', v', h1, h2⟩

/-- **While the certificate holds at some pass of an epoch, the old tape is used up at the next overflow.** -/
theorem cert_run : ∀ (j : Nat) (f f' : XF), Ep f → sIter j f = some f' →
    (∀ i g, i < j → sIter i f = some g → ¬ Ovf g) → Ovf f' → usd f'.y = true
  | 0, f, f', h, hj, _, ho => by
    simp only [sIter, Option.some.injEq] at hj; subst hj; exact ep_ovf f h ho
  | j + 1, f, f', h, hj, hn, ho => by
    simp only [sIter] at hj
    cases h1 : spass f with
    | none => simp [h1] at hj
    | some f1 =>
      simp only [h1, Option.bind_some] at hj
      refine cert_run j f1 f' (ep_step f f1 h (hn 0 f (by omega) rfl) h1) hj (fun i g hi hg => ?_) ho
      exact hn (i + 1) g (by omega) (by simp only [sIter, h1, Option.bind_some]; exact hg)

/-! ## From epoch to epoch -/

/-- The certificate holds at this pass or at a later one, with no overflow before. -/
def El (f : XF) : Prop := ∃ k, (∀ i g, i < k → sIter i f = some g → ¬ Ovf g) ∧ ∀ g, sIter k f = some g → Ep g

theorem Ep.el {f : XF} (h : Ep f) : El f :=
  ⟨0, fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun g hg => by
    simp only [sIter, Option.some.injEq] at hg; subst hg; exact h⟩

theorem el_ovf (f : XF) (h : El f) (ho : Ovf f) : usd f.y = true := by
  obtain ⟨k, h1, h2⟩ := h
  cases k with
  | zero => exact ep_ovf f (h2 f rfl) ho
  | succ k => exact absurd ho (h1 0 f (by omega) rfl)

theorem el_step (f f' : XF) (h : El f) (hn : ¬ Ovf f) (hs : spass f = some f') : El f' := by
  obtain ⟨k, h1, h2⟩ := h
  cases k with
  | zero => exact (ep_step f f' (h2 f rfl) hn hs).el
  | succ k =>
    refine ⟨k, fun i g hi hg => h1 (i + 1) g (by omega) ?_, fun g hg => h2 g ?_⟩ <;>
      simp only [sIter, hs, Option.bind_some] <;> exact hg

/-- What an overflow leaves: `1.1` alone, on which the next pass overflows again, or no groups. -/
theorem ovf_next (f f' : XF) (ho : Ovf f) (h : spass f = some f') :
    f'.gs = [] ∨ f.gs ≠ [(1, 1)] ∧ f'.gs = [(1, 1)] ∧ (K f.y → K f'.y) := by
  obtain ⟨q, hq⟩ := ho
  have hnp := dropWhile_head hq
  have ht : turn (f.gs.dropWhile isPass) = none := by rw [hq]; simp [turn]
  have hc : core f.gs = none := by simp only [core, ht]
  have hs : spass f = overflowX (f.gs.takeWhile isPass) q f.y := by
    unfold spass; rw [hc]; simp only
    split
    · rename_i P r _ h2; rw [ht] at h2; cases h2
    · unfold xpass; rw [hc]; simp only; rw [ht, hq]; cases f.gs.takeWhile isPass <;> rfl
  rw [hs] at h
  unfold overflowX at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
  · rename_i hq1
    split at h
    · simp only [Option.some.injEq] at h; subst h
      refine Or.inr ⟨?_, rfl, fun hK => ?_⟩
      · intro h1; rw [h1] at hq; simp [isPass] at hq; exact hq1 hq.symm
      · simp only [K, pad, List.append_assoc] at hK ⊢
        rw [tk_z, cvList, tk_cvl0 _ _ (pre_pass f.gs)]; exact hK
    · cases h

/-- The first frame of the next epoch with a far group: two or three passes after an overflow. -/
def post (f : XF) : Option XF :=
  (spass f).bind fun f1 => if f1.gs = [] then spass f1 else (spass f1).bind spass

def Mid (f : XF) : Prop :=
  (f.gs = [] ∧ ∀ g, spass f = some g → El g) ∨
    (f.gs = [(1, 1)] ∧ K f.y ∧ ∀ f1 g, spass f = some f1 → spass f1 = some g → El g)

theorem not_ovf_nil {f : XF} (h : f.gs = []) : ¬ Ovf f := by rintro ⟨q, hq⟩; rw [h] at hq; cases hq

theorem sIter_snoc : ∀ (j : Nat) (s : XF), sIter (j + 1) s = (sIter j s).bind spass
  | 0, s => by simp only [sIter, Option.bind_some]; cases spass s <;> rfl
  | j + 1, s => by
    rw [sIter]
    cases h : spass s with
    | none => simp [sIter, h]
    | some f => simp only [sIter, h, Option.bind_some]; rw [← sIter_snoc j f]; rfl

theorem inv_run (s : XF) (h0 : El s)
    (H : ∀ j f, sIter j s = some f → Ovf f → usd f.y = true → ∀ g, post f = some g → El g) :
    ∀ (j : Nat) (f : XF), sIter j s = some f → El f ∨ Mid f
  | 0, f, h => by simp only [sIter, Option.some.injEq] at h; subst h; exact Or.inl h0
  | j + 1, f', h => by
    rw [sIter_snoc, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, h⟩ := h
    rcases inv_run s h0 H j f hf with hE | ⟨-, hM⟩ | ⟨h1, hK, hM⟩
    · by_cases ho : Ovf f
      · have hu := el_ovf f hE ho
        have hp := H j f hf ho hu
        simp only [post, h, Option.bind_some] at hp
        rcases ovf_next f f' ho h with h2 | ⟨-, h2, h3⟩
        · refine Or.inr (Or.inl ⟨h2, fun g hg => hp g ?_⟩); rw [ite_eq_left h2]; exact hg
        · refine Or.inr (Or.inr ⟨h2, h3 (usd_K hu), fun f1 g hf1 hg => hp g ?_⟩)
          rw [ite_eq_right (by rw [h2]; simp), hf1]; exact hg
      · exact Or.inl (el_step f f' hE ho h)
    · exact Or.inl (hM f' h)
    · rcases ovf_next f f' ⟨1, by rw [h1]; rfl⟩ h with h2 | ⟨h2, -⟩
      · exact Or.inr (Or.inl ⟨h2, fun g hg => hM f' g h hg⟩)
      · exact absurd h1 h2

/-- If the certificate holds at some pass after every overflow whose old tape was used up, every overflow finds a readable tape. -/
theorem all_K (s : XF) (h0 : El s)
    (H : ∀ j f, sIter j s = some f → Ovf f → usd f.y = true → ∀ g, post f = some g → El g) (j : Nat) (f : XF)
    (h : sIter j s = some f) (ho : Ovf f) : K f.y := by
  rcases inv_run s h0 H j f h with hE | ⟨h1, -⟩ | ⟨-, hK, -⟩
  · exact usd_K (el_ovf f hE ho)
  · exact absurd ho (not_ovf_nil h1)
  · exact hK

/-- The certificate at a frame, with `fr` and `v` read off its groups. -/
def epB (n : Nat) (f : XF) : Bool := match f.gs with
  | (p, 1) :: t => decide (2 ≤ p) && gc t && cert n p f.y (pot t)
  | gs => gc gs && cert n 1 f.y (pot gs)

theorem epB_sound (n : Nat) (f : XF) (h : epB n f = true) : Ep f := by
  unfold epB at h
  split at h
  · rename_i p t hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr ⟨n, p, _, Or.inr (Or.inr ⟨h.1.1, t, hg, h.1.2, Int.le_refl _⟩), h.2⟩
  · rename_i hg
    simp only [Bool.and_eq_true] at h
    exact Or.inr ⟨n, 1, _, Or.inr (Or.inl ⟨rfl, h.1, hg, Int.le_refl _⟩), h.2⟩

/-- The group lists at two overflows, nearest group first: start E after 35 passes, start A after 113. -/
def runs (l : List (Grp × Nat)) : List Grp := l.flatMap fun x => List.replicate x.2 x.1
def wE1 : List Grp := runs [((2, 2), 4), ((4, 3), 1), ((2, 2), 1), ((2, 5), 1), ((2, 3), 1), ((2, 5), 1), ((4, 3), 1),
  ((2, 3), 1), ((2, 5), 1), ((1, 4), 1)]
def wA1 : List Grp := runs [((2, 2), 28), ((2, 5), 1), ((2, 2), 13), ((4, 3), 1), ((2, 2), 6), ((4, 3), 1), ((2, 2), 3),
  ((2, 5), 1), ((2, 2), 2), ((3, 6), 1), ((3, 5), 1), ((2, 6), 1), ((1, 4), 1)]
/-- The certificate holds after these two overflows, with either form of the used-up old tape. -/
theorem known_ep : ([(wE1, 200), (wA1, 300)].all fun x => [[], [false, true, false, true]].all fun y =>
    match post ⟨x.1, y⟩ with | some g => epB x.2 g | none => false) = true := by decide +kernel

theorem ep_startE : Ep Start.startE := Or.inl rfl
theorem ep_startA : Ep Start.startA :=
  Or.inr ⟨1, 6, pot [(5, 1), (2, 3), (6, 8), (1, 3)], Or.inr (Or.inr ⟨by decide, _, rfl, by decide +kernel, Int.le_refl _⟩),
    by decide +kernel⟩

/-- **Neither machine with start A halts if after every overflow with a used-up old tape the certificate holds
at some pass before the next overflow.** -/
theorem never_halt_A_cert
    (H : ∀ j f, sIter j Start.startA = some f → Ovf f → usd f.y = true → ∀ g, post f = some g → El g) :
    ¬ H89727.HaltsFromBlank ∧ ¬ Halts Link.H71717 (blankCfg .A) :=
  never_halt_A_ovf (all_K _ ep_startA.el H)

/-- **The same for the two machines with start E.** -/
theorem never_halt_E_cert
    (H : ∀ j f, sIter j Start.startE = some f → Ovf f → usd f.y = true → ∀ g, post f = some g → El g) :
    ¬ Halts Link.H87823 (blankCfg .A) ∧ ¬ Halts Link.H149064 (blankCfg .A) :=
  never_halt_E_ovf (all_K _ ep_startE.el H)

end U89727.ReadCert
