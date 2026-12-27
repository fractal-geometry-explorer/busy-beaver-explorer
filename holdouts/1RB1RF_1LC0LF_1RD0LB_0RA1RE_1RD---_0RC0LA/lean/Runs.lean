import Grow

/-!
# Every run of `2.2` is bounded by the size of what lies beyond it

`up` is an upper potential: every pass lowers it by at least one (`up_core`), and `up + 2 ≤ 4 * 2 ^ (cap + big)`
(`up_le`), where `big` counts the groups `p.1` with `p ≥ 3`.  A carry has to go through all groups beyond a run of W's
(`2.2`) before the run gets one longer.  So `run + up` of the groups beyond never grows (`core_R`), and

  `r + up L + 2 ≤ 5 * 2 ^ (cap L + N)`   for every run of `r` W's with the groups `L` beyond it,

where `N` counts the inner groups `p.1`, `p ≥ 3`, written so far in the epoch.  Reading an old tape writes at most one more of
these than the tape has a's and d's inside clusters (`tab`, `tab_ok`).  `run_bound` puts this together: it holds at every
pass from one overflow to the next, for any old tape of the usual tokens.
-/

namespace U89727.Runs

open TM U89727 GroupPot ReadCert Grow

/-! ## The upper potential -/

def cu (g : Grp) : Nat := ex g / 3 + if (if g.2 = 1 then ex g % 3 ≠ 0 else ex g % 3 = 2) then 1 else 0
def beT : List (List Int) :=
  [[2, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [2, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [2, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [2, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [2, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [2, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [0, 0, 0, 1, 1, 1, 3, 3, 3, 7, 7, 7],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def be (g : Grp) : Int := (beT.getD (g.1 - 2) []).getD (g.2 - 1) 0
def isBig (g : Grp) : Nat := if g.2 = 1 ∧ 3 ≤ g.1 then 1 else 0
def big : List Grp → Nat
  | [] => 0
  | g :: t => isBig g + big t

/-- How many carries can still pass, at most. -/
def up : List Grp → Int
  | [] => 0
  | g :: t => if g.1 = 1 then 4 - g.2 else 2 ^ cu g * up t + be g

def li : List Grp → Nat × Int
  | [] => (0, 0)
  | g :: t => (cu g + (li t).1, 2 ^ cu g * (li t).2 + be g)

/-- The far group is `1.2`, `1.3` or `1.4`. -/
def far4 (gs : List Grp) : Bool := gs.all fun g => decide (g.1 ≠ 1) || decide (g.2 ≤ 4)

theorem up_append : ∀ (a t : List Grp), a.all cl = true → up (a ++ t) = 2 ^ (li a).1 * up t + (li a).2
  | [], t, _ => by simp [li]
  | g :: a, t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := cl_two h.1
    simp only [List.cons_append, up, show ¬ g.1 = 1 by omega, ite_false, up_append a t h.2, li, Int.pow_add, Int.mul_add,
      Int.mul_assoc, Int.add_assoc]

theorem big_append : ∀ a b : List Grp, big (a ++ b) = big a + big b
  | [], b => by simp [big]
  | g :: a, b => by simp only [List.cons_append, big, big_append a b]; omega

theorem far4_cl {a : List Grp} (h : a.all cl = true) : far4 a = true := by
  refine List.all_eq_true.mpr fun g hg => ?_
  have := cl_two (List.all_eq_true.mp h g hg)
  simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
theorem far4_append {a t : List Grp} (h : a.all cl = true) (ht : far4 t = true) : far4 (a ++ t) = true := by
  simp only [far4, List.all_append, Bool.and_eq_true]; exact ⟨far4_cl h, ht⟩

/-! ## Local facts, over the table -/

def W : Grp := (2, 2)
/-- No two W's in a row (`j = 1`: a W comes before). -/
def tame : Nat → List Grp → Bool
  | _, [] => true
  | j, g :: a => !(j == 1 && g == W) && tame (if g = W then 1 else 0) a
/-- Whether a W comes last. -/
def en : Nat → List Grp → Nat
  | j, [] => j
  | _, g :: a => en (if g = W then 1 else 0) a

def okG (g : Grp) : Bool :=
  !cl g || (decide (0 ≤ be g) && decide (be g + 2 ≤ 2 * 2 ^ cu g) && decide (cu g ≤ cp g + isBig g) &&
    if isPass g then
      decide ((li (Rs g)).1 ≤ cu g) && decide ((li (Rs g)).2 + 1 ≤ 2 ^ cu g + be g) && big (Rs g) == 0 &&
      (g == W || (tame 1 (Rs g))) &&
      (List.range 6).all fun P => decide ((li (MRs g (P + 3))).1 ≤ (li [g, (P + 2, 1)]).1) &&
        decide ((li (MRs g (P + 3))).2 + 1 ≤ (li [g, (P + 2, 1)]).2) && big (MRs g (P + 3)) == 0 &&
        tame 1 (MRs g (P + 3)) && en 0 (MRs g (P + 3)) == 0
    else !(decide (4 ≤ g.2) && g.2 % 3 == 1) || (decide ((li (cturn g)).1 ≤ cu g) && decide ((li (cturn g)).2 + 1 ≤ be g) &&
      big (cturn g) == 0 && tame 1 (cturn g) && en 0 (cturn g) == 0))

theorem all_G : table.all okG = true := by decide +kernel

theorem okG_of {g : Grp} (h : cl g = true) : okG g = true := List.all_eq_true.mp all_G g (mem_table (cl_inT h))

theorem G_basic {g : Grp} (h : cl g = true) : 0 ≤ be g ∧ be g + 2 ≤ 2 * 2 ^ cu g ∧ cu g ≤ cp g + isBig g := by
  have := okG_of h
  simp only [okG, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩

theorem G_pass {g : Grp} (h : cl g = true) (hp : isPass g = true) : (li (Rs g)).1 ≤ cu g ∧
    (li (Rs g)).2 + 1 ≤ 2 ^ cu g + be g ∧ big (Rs g) = 0 ∧ (g = W ∨ tame 1 (Rs g) = true) := by
  have := okG_of h
  simp only [okG, h, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, ite_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true] at this
  exact ⟨this.2.1.1.1.1, this.2.1.1.1.2, this.2.1.1.2, this.2.1.2⟩

theorem G_turn {g : Grp} (h : cl g = true) (hp : isPass g = true) {p : Nat} (hp2 : 2 ≤ p) (hp7 : p ≤ 7) :
    (li (MRs g (p + 1))).1 ≤ (li [g, (p, 1)]).1 ∧ (li (MRs g (p + 1))).2 + 1 ≤ (li [g, (p, 1)]).2 ∧
    big (MRs g (p + 1)) = 0 ∧ tame 1 (MRs g (p + 1)) = true ∧ en 0 (MRs g (p + 1)) = 0 := by
  have := okG_of h
  simp only [okG, h, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, ite_true] at this
  have := List.all_eq_true.mp this.2.2 (p - 2) (List.mem_range.mpr (by omega))
  rw [show p - 2 + 3 = p + 1 by omega, show p - 2 + 2 = p by omega] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem G_C {g : Grp} (h : cl g = true) (hp : isPass g = false) (h4 : 4 ≤ g.2) (h3 : g.2 % 3 = 1) :
    (li (cturn g)).1 ≤ cu g ∧ (li (cturn g)).2 + 1 ≤ be g ∧ big (cturn g) = 0 ∧ tame 1 (cturn g) = true ∧
    en 0 (cturn g) = 0 := by
  have := okG_of h
  simp only [okG, h, hp, h4, h3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.false_eq_true, ite_false, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.2.1.1.1.1, this.2.1.1.1.2, this.2.1.1.2, this.2.1.2, this.2.2⟩

theorem pw (n : Nat) : (1 : Int) ≤ 2 ^ n := by have := pow_pos' n; omega

/-! ## Three facts about whole lists -/

theorem up_nonneg : ∀ gs : List Grp, gc gs = true → far4 gs = true → 0 ≤ up gs
  | [], h, _ => by simp [gc] at h
  | g :: t, h, h4 => by
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases gc_cases h with ⟨rfl, hf⟩ | ⟨h1, h2⟩
    · simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [up, hf.1.1, ite_true]; omega
    · have := cl_two h1; have := G_basic h1
      have := Int.mul_nonneg (Int.le_of_lt (pow_pos' (cu g))) (up_nonneg t h2 h4.2)
      simp only [up, show ¬ g.1 = 1 by omega, ite_false]; omega

/-- **The potential is at most about `2 ^ cap`.** -/
theorem up_le : ∀ gs : List Grp, gc gs = true → far4 gs = true → up gs + 2 ≤ 4 * 2 ^ (cap gs + big gs)
  | [], h, _ => by simp [gc] at h
  | g :: t, h, h4 => by
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases gc_cases h with ⟨rfl, hf⟩ | ⟨h1, h2⟩
    · simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      have := pw (cap [g] + big [g])
      simp only [up, hf.1.1, ite_true]; omega
    · have := cl_two h1; obtain ⟨-, hb, hc⟩ := G_basic h1
      have hn := up_nonneg t h2 h4.2
      have ih := Int.mul_le_mul_of_nonneg_left (up_le t h2 h4.2) (Int.le_of_lt (pow_pos' (cu g)))
      have hm : (2 : Int) ^ (cu g + (cap t + big t)) ≤ 2 ^ (cap (g :: t) + big (g :: t)) :=
        pow_mono (by simp only [cap, big]; omega)
      rw [Int.pow_add] at hm
      rw [Int.mul_add, Int.mul_left_comm] at ih
      simp only [up, show ¬ g.1 = 1 by omega, ite_false]; omega

theorem cl_of_p1 {p : Nat} {r : List Grp} (h : gc ((p, 1) :: r) = true) : cl (p, 1) = true ∧ p ≤ 7 ∧ gc r = true := by
  rcases gc_cases h with ⟨-, hf⟩ | ⟨h1, h2⟩
  · simp [isFar] at hf
  · refine ⟨h1, ?_, h2⟩
    simp [cl] at h1; omega

/-- **Every pass whose carry turns inside the groups lowers `up`**, and writes no `p.1` with `p ≥ 3`. -/
theorem up_core : ∀ gs o : List Grp, gc gs = true → far4 gs = true → core gs = some o →
    up o + 1 ≤ up gs ∧ big o ≤ big gs ∧ far4 o = true
  | [], _, h, _, _ => by simp [gc] at h
  | g :: t, o, hG, h4, h => by
    have h4' := h4
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4'
    rcases gc_cases hG with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · obtain ⟨p, q⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hq⟩, -⟩ := hf
      by_cases hp : isPass (1, q) = true
      · rcases core_split _ _ _ hp h with ⟨o', ho, -⟩ | ⟨-, rfl⟩ | ⟨p, r, hh, -⟩
        · simp [core, turn, splitLast] at ho
        · have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases this with rfl | rfl | rfl
          · decide
          · decide
          · cases hp
        · cases hh
      · have hp' : isPass (1, q) = false := by simpa using hp
        simp [core, hp', turn] at h
    · have hne : ¬ g.1 = 1 := by have := cl_two hT; omega
      have hA := pow_pos' (cu g)
      have hup : up (g :: t) = 2 ^ cu g * up t + be g := by simp only [up, hne, ite_false]
      have hcl := List.all_eq_true.mp all_cl g (mem_table (cl_inT hT))
      by_cases hp : isPass g = true
      · simp only [okCl, hT, hp, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true] at hcl
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · obtain ⟨ih, ihb, ih4⟩ := up_core t o' hGt h4'.2 ho
          obtain ⟨c1, c2, c3, -⟩ := G_pass hT hp
          have h0 := up_nonneg o' (core_gc _ _ hGt ho) ih4
          refine ⟨?_, by simp only [big_append, big]; omega, far4_append hcl.1 ih4⟩
          rw [up_append _ _ hcl.1, hup]
          have e1 := Int.mul_le_mul_of_nonneg_right (pow_mono c1) h0
          have e2 := Int.mul_le_mul_of_nonneg_left ih (Int.le_of_lt hA)
          rw [Int.mul_add, Int.mul_one] at e2
          omega
        · simp [gc] at hGt
        · obtain ⟨h2, hp7, h3⟩ := cl_of_p1 hGt
          have hm := List.all_eq_true.mp hcl.2 (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega] at hm
          obtain ⟨c1, c2, c3, -⟩ := G_turn hT hp hp2 hp7
          have h4r : far4 r = true := by
            have := h4'.2; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.2
          have h0 := up_nonneg r h3 h4r
          refine ⟨?_, by simp only [big_append, big]; omega, far4_append hm h4r⟩
          have e : up (g :: (p, 1) :: r) = 2 ^ (li [g, (p, 1)]).1 * up r + (li [g, (p, 1)]).2 :=
            up_append [g, (p, 1)] r (by simp [hT, h2])
          rw [e, up_append _ _ hm]
          have := Int.mul_le_mul_of_nonneg_right (pow_mono c1) h0
          omega
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        simp only [okCl, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false] at hcl
        obtain ⟨c1, c2, c3, -⟩ := G_C hT hp' hq4 hq3
        have h0 := up_nonneg t hGt h4'.2
        refine ⟨?_, by simp only [big_append, big]; omega, far4_append hcl h4'.2⟩
        rw [up_append _ _ hcl, hup]
        have := Int.mul_le_mul_of_nonneg_right (pow_mono c1) h0
        omega

/-! ## The bound for all runs -/

/-- `j` W's before the groups `gs` are not too many, for the size beyond them. -/
def Q (N j : Nat) (gs : List Grp) : Prop := j = 0 ∨ (j : Int) + up gs + 2 ≤ 5 * 2 ^ (cap gs + N)
/-- The same for every run in `gs`, with `j` W's before `gs`. -/
def R (N : Nat) : Nat → List Grp → Prop
  | _, [] => True
  | j, g :: t => Q N j (g :: t) ∧ R N (if g = W then j + 1 else 0) t

theorem Q_mono {N N' j j' : Nat} {gs : List Grp} (hN : N ≤ N') (hj : j' ≤ j) (h : Q N j gs) : Q N' j' gs := by
  have := pow_mono (show cap gs + N ≤ cap gs + N' by omega)
  unfold Q at *; omega
theorem R_mono {N N' : Nat} (hN : N ≤ N') : ∀ {j j' : Nat} {gs : List Grp}, j' ≤ j → R N j gs → R N' j' gs
  | _, _, [], _, _ => trivial
  | j, j', g :: t, hj, h => ⟨Q_mono hN hj h.1, R_mono hN (by split <;> omega) h.2⟩

theorem Q_one {N : Nat} {gs : List Grp} (h : gc gs = true) (h4 : far4 gs = true) (hb : big gs ≤ N) : Q N 1 gs := by
  have := up_le gs h h4; have := pw (cap gs + big gs)
  have := pow_mono (show cap gs + big gs ≤ cap gs + N by omega)
  unfold Q; omega

theorem R_app {N : Nat} {o : List Grp} (ho : gc o = true) (h4 : far4 o = true) : ∀ (a : List Grp) (j : Nat), j ≤ 1 →
    a.all cl = true → tame j a = true → big (a ++ o) ≤ N → R N (en j a) o → R N j (a ++ o)
  | [], _, _, _, _, _, h => h
  | g :: a, j, hj, hc, ht, hb, h => by
    have hq := Q_one (gc_append hc ho) (far4_append hc h4) hb
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [tame, Bool.and_eq_true] at ht
    simp only [List.cons_append, big] at hb
    refine ⟨Q_mono (Nat.le_refl _) hj hq, ?_⟩
    have ih := R_app ho h4 a (if g = W then 1 else 0) (by split <;> omega) hc.2 ht.2 (by omega) h
    refine R_mono (Nat.le_refl _) ?_ ih
    split
    · rename_i hg
      have : j ≠ 1 := by rintro rfl; simp [hg] at ht
      omega
    · omega

/-- The first run only matters at the front. -/
theorem R_head {N j : Nat} {a o : List Grp} (ha : tame 1 a = true) (hne : a ≠ []) (hq : Q N j (a ++ o)) (h : R N 0 (a ++ o)) :
    R N j (a ++ o) := by
  cases a with
  | nil => exact absurd rfl hne
  | cons g a =>
    have hg : g ≠ W := by rintro rfl; simp [tame] at ha
    have h2 := h.2
    rw [ite_eq_right hg] at h2
    refine ⟨hq, ?_⟩
    rw [ite_eq_right hg]; exact h2

theorem en_le : ∀ (a : List Grp) (j : Nat), j ≤ 1 → en j a ≤ 1
  | [], _, h => h
  | g :: a, _, _ => en_le a _ (by split <;> omega)

theorem tame_zero : ∀ a : List Grp, tame 1 a = true → tame 0 a = true
  | [], _ => rfl
  | g :: a, h => by simp only [tame, Bool.and_eq_true] at h ⊢; exact ⟨by simp, h.2⟩

/-- **A pass makes no run too long**; even one more W in front would be allowed. -/
theorem core_R {N : Nat} : ∀ (gs o : List Grp) (j : Nat), gc gs = true → far4 gs = true → big gs ≤ N → core gs = some o →
    R N j gs → R N (j + 1) o
  | [], _, _, h, _, _, _, _ => by simp [gc] at h
  | g :: t, o, j, hG, h4, hb, h, hR => by
    obtain ⟨hu, hbo, h4o⟩ := up_core _ _ hG h4 h
    have hgo := core_gc _ _ hG h
    have hQ : Q N (j + 1) o := by
      have hc := pow_mono (show cap (g :: t) + N ≤ cap o + N by have := cap_core _ _ hG h; omega)
      rcases hR.1 with rfl | h1
      · exact Q_one hgo h4o (by omega)
      · refine Or.inr ?_
        rw [Int.natCast_add]; omega
    have h4' := h4
    simp only [far4, List.all_cons, Bool.and_eq_true] at h4'
    simp only [big] at hb
    rcases gc_cases hG with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · obtain ⟨p, q⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hq⟩, -⟩ := hf
      have hq4 : q ≤ 4 := by simpa using h4'.1
      by_cases hp : isPass (1, q) = true
      · rcases core_split _ _ _ hp h with ⟨o', ho, -⟩ | ⟨-, rfl⟩ | ⟨p, r, hh, -⟩
        · simp [core, turn, splitLast] at ho
        · have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases this with rfl | rfl | rfl
          · exact ⟨hQ, trivial⟩
          · exact ⟨hQ, trivial⟩
          · cases hp
        · cases hh
      · have hp' : isPass (1, q) = false := by simpa using hp
        simp [core, hp', turn] at h
    · have hcl := List.all_eq_true.mp all_cl g (mem_table (cl_inT hT))
      by_cases hp : isPass g = true
      · simp only [okCl, hT, hp, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true] at hcl
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · have ih := fun i => core_R (N := N) t o' i hGt h4'.2 (by omega) ho
          obtain ⟨-, hb', h4p⟩ := up_core _ _ hGt h4'.2 ho
          obtain ⟨-, -, c3, c4⟩ := G_pass hT hp
          by_cases hg : g = W
          · subst hg
            have h2 := hR.2
            rw [ite_eq_left rfl] at h2
            exact ⟨hQ, show R N (j + 1 + 1) o' from ih _ h2⟩
          · have c4 := c4.resolve_left hg
            have hR2 := hR.2
            rw [ite_eq_right hg] at hR2
            refine R_head c4 (by unfold Rs; split <;> simp) hQ ?_
            exact R_app (core_gc _ _ hGt ho) h4p _ 0 (by omega) hcl.1 (tame_zero _ c4)
              (by rw [big_append]; omega) (R_mono (Nat.le_refl _) (en_le _ _ (by omega)) (ih _ hR2))
        · simp [gc] at hGt
        · obtain ⟨h2, hp7, h3⟩ := cl_of_p1 hGt
          have hm := List.all_eq_true.mp hcl.2 (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega] at hm
          obtain ⟨-, -, c3, c4, c5⟩ := G_turn hT hp hp2 hp7
          simp only [big] at hb
          have hR2 := hR.2.2
          rw [ite_eq_right (by simp [W])] at hR2
          refine R_head c4 (by unfold MRs; split <;> simp) hQ ?_
          exact R_app h3 (by have := h4'.2; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.2) _ 0 (by omega) hm
            (tame_zero _ c4) (by rw [big_append]; omega) (by rw [c5]; exact hR2)
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        simp only [okCl, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false] at hcl
        obtain ⟨-, -, c3, c4, c5⟩ := G_C hT hp' hq4 hq3
        have hR2 := hR.2
        rw [ite_eq_right (by rintro rfl; cases hp')] at hR2
        refine R_head c4 (by simp [cturn]) hQ ?_
        exact R_app hGt h4'.2 _ 0 (by omega) hcl (tame_zero _ c4) (by rw [big_append]; omega) (by rw [c5]; exact hR2)

/-- `R` spelled out. -/
theorem R_run {N : Nat} : ∀ (A : List Grp) (r j : Nat) (L : List Grp), L ≠ [] → 1 ≤ r →
    R N j (A ++ List.replicate r W ++ L) → (r : Int) + up L + 2 ≤ 5 * 2 ^ (cap L + N) := by
  have h0 : ∀ (r j : Nat) (L : List Grp), L ≠ [] → 1 ≤ j + r → R N j (List.replicate r W ++ L) →
      ((j + r : Nat) : Int) + up L + 2 ≤ 5 * 2 ^ (cap L + N) := by
    intro r
    induction r with
    | zero =>
      intro j L hL hj h
      cases L with
      | nil => exact absurd rfl hL
      | cons g t => have := h.1; unfold Q at this; simp only [Nat.add_zero] at *; omega
    | succ r ih =>
      intro j L hL _ h
      have := ih (j + 1) L hL (by omega) h.2
      rw [show j + (r + 1) = j + 1 + r by omega]; exact this
  intro A
  induction A with
  | nil =>
    intro r j L hL hr h
    have := h0 r 0 L hL (by omega) (R_mono (Nat.le_refl _) (Nat.zero_le _) h)
    rwa [Nat.zero_add] at this
  | cons g A ih => intro r j L hL hr h; exact ih r _ L hL hr h.2

/-! ## Reading an old tape to its very end -/

/-- An automaton that reads the tokens: from the class `l < 10` and a token to the next class and a weight (a number or a word).  Class 10: only
`0101 0101 ...` is left; class 11: only blank. -/
abbrev Aut (M : Type) := Nat → Grp → Nat × M
/-- The total weight. -/
def tot {M : Type} [Add M] [Zero M] (st : Aut M) : Nat → List Grp → M
  | _, [] => 0
  | l, t :: T => (st l t).2 + tot st (st l t).1 T

/-- The a's and d's that do not come right after a W. -/
def ins (l : Nat) (t : Grp) : Int := if (t = (2, 5) ∨ t = (4, 3)) ∧ l ≠ 0 then 1 else 0
/-- Class 0 after a W, 2 after another token; the weight counts the a's and d's inside clusters. -/
def sI : Aut Int := fun l t => (if t = W then 0 else 2, ins l t)
theorem sI_lt : ∀ l t, (sI l t).1 < 10 := fun l t => by unfold sI; simp only; split <;> omega

/-- `k` holds for every reading, whatever is left of the old tape: tokens, then `0101`'s, then blank. -/
def ck {M : Type} [Add M] (st : Aut M) (k : List Grp → Nat → List Bool → Nat → M → Bool) :
    Nat → Nat → Nat → List Grp → List Bool → Nat → M → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, p, q, acc, b, l, w =>
    if (b.length < 4 ∨ b.all (· == false) = true) ∧ b.take 2 ≠ [true, false] then
      (decide (10 ≤ l) || toks.all fun t => ck st k n p q acc (b ++ cvw t) (st l t).1 (w + (st l t).2)) &&
      (l == 11 || ck st k n p q acc (b ++ [false, true, false, true]) 10 w) &&
      if b.all (· == false) then (if q = 0 then k acc p [] 11 w else k ((p, q) :: acc) 0 [] 11 w)
      else l != 11 && ck st k n p q acc (b ++ [false, false, false, false]) 11 w
    else match b with
      | true :: false :: b => ck st k n p (q + 1) acc b l w
      | false :: true :: false :: false :: b =>
        if q = 0 then ck st k n (p + 2) 0 acc b l w else ck st k n 2 0 ((p, q) :: acc) b l w
      | false :: false :: true :: false :: b =>
        if q = 0 then ck st k n (p + 2) 0 acc b l w else if q = 1 then ck st k n (p + 3) 0 acc b l w
        else ck st k n 3 0 ((p, q - 1) :: acc) b l w
      | false :: true :: false :: true :: b => if q = 0 then k acc p b l w else k ((p, q) :: acc) 0 b l w
      | _ => false

def Z4 : List Bool := [false, true, false, true]
/-- What is left of the old tape. -/
def rst (T : List Grp) (m k : Nat) : List Bool := cells T ++ (repw m Z4 ++ zs k)
def Sd (l : Nat) (T : List Grp) (m k : Nat) : Prop :=
  l ≤ 11 ∧ (l = 10 → T = []) ∧ (l = 11 → T = [] ∧ m = 0) ∧ (l ≠ 11 → 4 ≤ k)

/-- What a finished reading satisfies, with the number of `0101`'s left at the end. -/
def Dm {M : Type} [Add M] [Zero M] (st : Aut M) (K : List Grp → Nat → List Bool → Nat → M → Bool) (l : Nat) (w : M) (T : List Grp) (m : Nat)
    (r : Option (List Grp × List Bool)) : Prop :=
  ∃ a y p b l' w' T' m' k', r = some (a, y) ∧ pad y = repw p [false, true] ++ false :: (b ++ rst T' m' k') ∧
    Sd l' T' m' k' ∧ Grow.Good T' ∧ w' + tot st l' T' = w + tot st l T ∧ m' ≤ m ∧ K a p b l' w' = true

/-- What a finished reading satisfies. -/
def Dn {M : Type} [Add M] [Zero M] (st : Aut M) (K : List Grp → Nat → List Bool → Nat → M → Bool) (l : Nat) (w : M) (T : List Grp)
    (r : Option (List Grp × List Bool)) : Prop :=
  ∃ a y p b l' w' T' m' k', r = some (a, y) ∧ pad y = repw p [false, true] ++ false :: (b ++ rst T' m' k') ∧
    Sd l' T' m' k' ∧ Grow.Good T' ∧ w' + tot st l' T' = w + tot st l T ∧ K a p b l' w' = true

theorem zs_app (b : List Bool) (h : b.all (· == false) = true) (k : Nat) : b ++ zs k = zs (b.length + k) := by
  have e : b = List.replicate b.length false := List.eq_replicate_iff.2 ⟨rfl, fun x hx => by
    simpa using List.all_eq_true.1 h x hx⟩
  conv => lhs; rw [e]
  exact List.replicate_append_replicate

theorem ck_scanM {M : Type} [Add M] [Zero M] (ha : ∀ x y z : M, x + y + z = x + (y + z)) (st : Aut M) (hst : ∀ l t, (st l t).1 < 10) (K : List Grp → Nat → List Bool → Nat → M → Bool) :
    ∀ (n p q : Nat) (acc : List Grp) (b : List Bool) (l : Nat) (w : M) (T : List Grp) (m k : Nat), Grow.Good T → Sd l T m k →
    ck st K n p q acc b l w = true → Dm st K l w T m (scan p q acc (b ++ rst T m k))
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ck] at h
  | n + 1, p, q, acc, b, l, w, T, m, k, hG, hS, h => by
    unfold ck at h
    split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨s0, s1, s2, s3⟩ := hS
      cases T with
      | cons t T =>
        have hl : ¬ 10 ≤ l := by
          have a : l ≠ 10 := fun e => by cases s1 e
          have b : l ≠ 11 := fun e => by cases (s2 e).1
          omega
        have h3 : Grow.Good T := fun x hx => hG x (List.mem_cons_of_mem _ hx)
        have hc := hst l t
        have := ck_scanM ha st hst K n p q acc _ _ _ T m k h3 ⟨by omega, fun e => by omega, fun e => by omega, fun _ => s3 (by omega)⟩
          (h1.resolve_left hl t (hG t List.mem_cons_self))
        rw [show b ++ rst (t :: T) m k = b ++ cvw t ++ rst T m k by simp [rst, cells, List.append_assoc]]
        obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hm, hk⟩ := this
        exact ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, by rw [hw, ha]; rfl, hm, hk⟩
      | nil =>
        cases m with
        | succ m =>
          have hl : l ≠ 11 := fun e => by cases (s2 e).2
          have := ck_scanM ha st hst K n p q acc _ 10 w [] m k hG ⟨by omega, fun _ => rfl, fun e => (by cases e), fun _ => s3 hl⟩ (h2.resolve_left hl)
          rw [show b ++ rst [] (m + 1) k = b ++ [false, true, false, true] ++ rst [] m k by
            simp [rst, cells, repw_cons, Z4, List.append_assoc]]
          obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hm, hk⟩ := this
          exact ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, by omega, hk⟩
        | zero =>
          split at h3
          · rename_i hz
            have hz : b.all (· == false) = true := List.all_eq_true.mpr fun x hx => by simpa using hz x hx
            have e : b ++ rst [] 0 k = zs (b.length + k) := by rw [← zs_app b hz k]; rfl
            rw [e, zs, scan_zeros]
            split at h3 <;> rename_i hq
            · exact ⟨_, _, p, [], 11, w, [], 0, 3, by rw [ite_eq_left hq], rfl, ⟨by omega, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩,
                hG, rfl, Nat.le_refl _, h3⟩
            · exact ⟨(p, q) :: acc, [], 0, [], 11, w, [], 0, 3, by rw [ite_eq_right hq], rfl, ⟨by omega, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩,
                hG, rfl, Nat.le_refl _, h3⟩
          · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
            have hk := s3 h3.1
            have := ck_scanM ha st hst K n p q acc _ 11 w [] 0 (k - 4) hG ⟨by omega, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ h3.2
            rw [show b ++ rst [] 0 k = b ++ [false, false, false, false] ++ rst [] 0 (k - 4) by
              rw [List.append_assoc]; congr 1
              show zs k = List.replicate 4 false ++ zs (k - 4)
              rw [zs, zs, List.replicate_append_replicate]; congr 1; omega]
            exact this
    · split at h
      · rw [List.cons_append, List.cons_append, scan]
        exact ck_scanM ha st hst K n _ _ _ _ _ _ T m k hG hS h
      · simp only [List.cons_append, scan]
        split at h <;> rename_i hq <;> simp only [hq, ite_true, ite_false] <;> exact ck_scanM ha st hst K n _ _ _ _ _ _ T m k hG hS h
      · simp only [List.cons_append, scan]
        split at h
        · rename_i hq; simp only [hq, ite_true]; exact ck_scanM ha st hst K n _ _ _ _ _ _ T m k hG hS h
        · rename_i hq
          simp only [hq, ite_false]
          split at h <;> rename_i hq1 <;> simp only [hq1, ite_true, ite_false] <;> exact ck_scanM ha st hst K n _ _ _ _ _ _ T m k hG hS h
      · rename_i b _
        simp only [List.cons_append, scan]
        have hS' : Sd l T m (k + 4) := ⟨hS.1, hS.2.1, hS.2.2.1, fun _ => by omega⟩
        have hr : rst T m k ++ [false, false, false, false] = rst T m (k + 4) := by
          simp only [rst, List.append_assoc, show [false, false, false, false] = zs 4 from rfl]
          simp only [zs, List.replicate_append_replicate]
        split at h <;> rename_i hq <;> simp only [hq, ite_true, ite_false]
        · exact ⟨_, _, p, b, l, w, T, m, k + 4, rfl, by simp only [pad, List.append_assoc, List.cons_append, hr], hS', hG, rfl, Nat.le_refl _, h⟩
        · exact ⟨_, _, 0, b, l, w, T, m, k + 4, rfl, by simp only [pad, List.append_assoc, List.cons_append, hr]; rfl, hS', hG, rfl, Nat.le_refl _, h⟩
      · cases h

theorem ck_scan {M : Type} [Add M] [Zero M] (ha : ∀ x y z : M, x + y + z = x + (y + z)) (st : Aut M) (hst : ∀ l t, (st l t).1 < 10) (K : List Grp → Nat → List Bool → Nat → M → Bool) :
    ∀ (n p q : Nat) (acc : List Grp) (b : List Bool) (l : Nat) (w : M) (T : List Grp) (m k : Nat), Grow.Good T → Sd l T m k →
    ck st K n p q acc b l w = true → Dn st K l w T (scan p q acc (b ++ rst T m k)) :=
  fun n p q acc b l w T m k hG hS h => by
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, -, hk⟩ := ck_scanM ha st hst K n p q acc b l w T m k hG hS h
    exact ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩

/-! ## The table -/

/-- 01's in front, cells left of a half-read token, front group (0 not known, 1 not `p.1`, `p` for `p.1`), class; and the
least number of inner a's and d's read minus inner `p.1` (`p ≥ 3`) written. -/
def tab : List ((Nat × List Bool × Nat × Nat) × Int) :=
  [((0, [], 1, 10), -1),
   ((0, [], 1, 11), -1),
   ((0, [], 2, 10), -1),
   ((0, [], 2, 11), -1),
   ((0, [], 4, 10), -1),
   ((0, [], 4, 11), -1),
   ((0, [], 5, 10), -1),
   ((0, [], 5, 11), -1),
   ((0, [], 6, 10), -1),
   ((0, [], 6, 11), -1),
   ((0, [false, false, true, false], 1, 2), -1),
   ((0, [false, false, true, false], 2, 0), -1),
   ((0, [false, false, true, false], 4, 0), -1),
   ((0, [false, false, true, false], 5, 0), -1),
   ((0, [false, false, true, false], 6, 0), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, false, true, false], 1, 0), 0),
   ((0, [false, true, false, false, true, false], 1, 2), -1),
   ((0, [false, true, false, false, true, false], 2, 2), -1),
   ((0, [false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, false, true, false], 6, 2), -1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), -1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((0, [false, true, false, true, false, false, true, false], 2, 2), -1),
   ((0, [false, true, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, true, false, false, true, false], 6, 2), -1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), -1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 5, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 6, 2), 0),
   ((2, [], 0, 10), -1),
   ((2, [], 0, 11), -1),
   ((3, [], 1, 10), -1),
   ((3, [], 1, 11), -1),
   ((3, [], 3, 10), -1),
   ((3, [], 3, 11), -1),
   ((3, [], 5, 10), -1),
   ((3, [], 5, 11), -1),
   ((3, [], 6, 10), -1),
   ((3, [], 6, 11), -1),
   ((3, [], 7, 10), -1),
   ((3, [], 7, 11), -1),
   ((3, [false, false, true, false], 1, 0), -1),
   ((3, [false, false, true, false], 3, 0), -1),
   ((3, [false, false, true, false], 5, 0), -1),
   ((3, [false, false, true, false], 6, 0), -1),
   ((3, [false, false, true, false], 7, 0), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 7, 2), -1),
   ((4, [], 0, 10), -1),
   ((4, [], 0, 11), -1),
   ((4, [false, false, true, false], 0, 0), -1),
   ((4, [false, false, true, false, false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, false, true, false], 0, 2), -1),
   ((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), -1),
   ((4, [false, true, false, true, false, false, true, false], 0, 2), -1),
   ((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), -1),
   ((4, [false, true, false, true, false, true, false, false, true, false], 0, 2), 0)]

def look (s : Nat × List Bool × Nat × Nat) : Option Int := (tab.find? fun r => r.1 == s).map (·.2)

/-- The reading ends in a row of the table that allows it; the weight `v` is that of the row before. -/
def fin (v : Int) (E : Bool) (a : List Grp) (p : Nat) (b : List Bool) (l : Nat) (w : Int) : Bool :=
  !(E && a.isEmpty) && a.all cl && tame 0 a && (!E || en 0 a == 0) && match look (p, b, frt a, l) with
    | some h => decide (big a.tail + h ≤ v + w)
    | none => false

def row (s : (Nat × List Bool × Nat × Nat) × Int) : Bool :=
  let y := repw s.1.1 [true, false] ++ s.1.2.1
  let fr := s.1.2.2.1
  (decide (2 ≤ fr) || ck sI (fin s.2 false) 60 2 0 [] y s.1.2.2.2 0) &&
  (fr == 1 || ck sI (fin s.2 true) 60 (if fr = 0 then 3 else fr + 1) 2 [] y s.1.2.2.2 0) &&
  decide (-1 ≤ s.2)

theorem tab_ok : tab.all row = true := by decide +kernel

/-! ## A whole epoch -/

/-- A frame of the epoch: every run bound holds, with the exceptions `N` at most the a's and d's inside clusters read so far
and one more; `C` counts those of the whole old tape. -/
def Fm (C : Int) (f : XF) : Prop :=
  ∃ N T m k p b fr l h, look (p, b, fr, l) = some h ∧ pad f.y = repw p [false, true] ++ false :: (b ++ rst T m k) ∧
    Sd l T m k ∧ Grow.Good T ∧ gc f.gs = true ∧ far4 f.gs = true ∧ R N 0 f.gs ∧ big f.gs.tail ≤ N ∧ N + h + tot sI l T ≤ C ∧
    ((fr = 0 ∧ Fr2 f.gs) ∨ (fr = 1 ∧ ∀ p r, f.gs ≠ (p, 1) :: r) ∨ (2 ≤ fr ∧ ∃ t, f.gs = (fr, 1) :: t))

theorem look_row {s : Nat × List Bool × Nat × Nat} {h : Int} (hs : look s = some h) : row (s, h) = true := by
  simp only [look, Option.map_eq_some_iff] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have h1 := List.mem_of_find?_eq_some hr
  have h2 := List.find?_some hr
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact List.all_eq_true.mp tab_ok r h1

/-- Putting the groups `a` that were read in front of `o`. -/
theorem fin_next {C v w : Int} {E : Bool} {a o : List Grp} {y b : List Bool} {p l m k N : Nat} {T : List Grp}
    (h : fin v E a p b l w = true) (hy : pad y = repw p [false, true] ++ false :: (b ++ rst T m k)) (hS : Sd l T m k)
    (hG : Grow.Good T) (ho : gc o = true) (h4 : far4 o = true) (hb : big o ≤ N)
    (hF : E = false → Fr2 o ∧ R N 1 o) (hR : R N 0 o) (hc : N + v + w + tot sI l T ≤ C) : Fm C ⟨a ++ o, y⟩ := by
  simp only [fin, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, ht⟩, he⟩, h3⟩ := h
  split at h3
  · rename_i h' hl
    simp only [decide_eq_true_eq] at h3
    have hR' : R (N + big a.tail) (en 0 a) o := by
      refine R_mono (Nat.le_add_right _ _) (Nat.le_refl _) ?_
      cases E with
      | false => exact R_mono (Nat.le_refl _) (en_le _ _ (by omega)) (hF rfl).2
      | true => simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at he; rw [he]; exact hR
    refine ⟨N + big a.tail, T, m, k, p, b, frt a, l, h', hl, hy, hS, hG, gc_append h2 ho, far4_append h2 h4, ?_, ?_, by omega, ?_⟩
    · cases a with
      | nil => exact hR'
      | cons g a =>
        simp only [List.all_cons, Bool.and_eq_true] at h2
        simp only [tame, Bool.and_eq_true] at ht
        refine ⟨Or.inl rfl, R_app ho h4 a _ (by split <;> omega) h2.2 ht.2 ?_ hR'⟩
        simp only [big_append, List.tail_cons]; omega
    · cases a with
      | nil =>
        have : big o.tail ≤ big o := by
          cases o with
          | nil => exact Nat.le_refl _
          | cons g t => simp only [List.tail_cons, big]; omega
        simp only [List.nil_append]; omega
      | cons g a => simp only [List.cons_append, List.tail_cons, big_append]; omega
    · cases a with
      | nil =>
        refine Or.inl ⟨rfl, (hF ?_).1⟩
        simpa using h1
      | cons g a =>
        obtain ⟨p', q'⟩ := g
        by_cases hq : q' = 1
        · subst hq
          simp only [List.all_cons, Bool.and_eq_true] at h2
          exact Or.inr (Or.inr ⟨cl_two h2.1, a ++ o, by simp [frt]⟩)
        · refine Or.inr (Or.inl ⟨by simp [frt, hq], fun p r h => ?_⟩)
          simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
          exact hq h.1.2
  · cases h3

/-- **One pass** keeps everything, until the next overflow. -/
theorem fm_step {C : Int} {f f' : XF} (hI : Fm C f) (hn : ¬ Ovf f) (hs : spass f = some f') : Fm C f' := by
  obtain ⟨N, T, m, k, p, b, fr, l, h, hl, hy, hS, hG, hg, h4, hR, hb, hc, hfr⟩ := hI
  have hr := look_row hl
  simp only [row, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨hC, hE⟩, -⟩ := hr
  have hy' : pad f.y = false :: (repw p [true, false] ++ b ++ rst T m k) := by
    rw [hy, Grow.flip]; simp [List.append_assoc]
  rcases spass_split f f' hs hn with ⟨o, ho, hs⟩ | ⟨-, ⟨h0, -⟩ | ⟨p', r, hp', hgs, hs⟩⟩
  · have hno : ∀ p t, f.gs ≠ (p, 1) :: t := by
      intro p t e
      rw [e] at ho
      have := core_nonpass (g := (p, 1)) (by simp [isPass]) ho
      simp at this
    have hf2 : fr < 2 := by
      rcases hfr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, t, ht⟩
      · omega
      · omega
      · exact absurd ht (hno _ _)
    have hbg : big f.gs ≤ N := by
      cases e : f.gs with
      | nil => exact Nat.zero_le _
      | cons g t =>
        rw [e] at hb
        have : isBig g = 0 := by
          obtain ⟨p, q⟩ := g
          have : q ≠ 1 := by rintro rfl; exact hno _ _ e
          simp [isBig, this]
        simp only [big, List.tail_cons] at *; omega
    obtain ⟨-, hbo, h4o⟩ := up_core _ _ hg h4 ho
    have hRo := core_R _ _ 0 hg h4 hbg ho hR
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩ := ck_scan Int.add_assoc sI sI_lt _ _ _ _ _ _ _ _ T m k hG hS (hC.resolve_left (by omega))
    simp only [scanC, hy', e, Option.map_some, Option.some.injEq] at hs
    rw [← hs]
    exact fin_next hk e2 S g (core_gc _ _ hg ho) h4o (by omega) (fun _ => ⟨core_fr2 ho, hRo⟩)
      (R_mono (Nat.le_refl _) (by omega) hRo) (by omega)
  · rw [h0] at hg; simp [gc] at hg
  · have hfr' : fr ≠ 1 ∧ p' = if fr = 0 then 2 else fr := by
      rcases hfr with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, t, ht⟩
      · exact ⟨by omega, by rw [ite_eq_left h]; exact h2 _ _ hgs⟩
      · exact absurd hgs (h2 _ _)
      · rw [ht] at hgs
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hgs
        exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact hgs.1.symm⟩
    have hE := hE.resolve_left hfr'.1
    rw [show (if fr = 0 then 3 else fr + 1) = p' + 1 by rw [hfr'.2]; split <;> omega] at hE
    rw [hgs] at hg h4 hR hb
    have h4r : far4 r = true := by simp only [far4, List.all_cons, Bool.and_eq_true] at h4; exact h4.2
    have hRr := hR.2
    rw [ite_eq_right (by simp [W])] at hRr
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩ := ck_scan Int.add_assoc sI sI_lt _ _ _ _ _ _ _ _ T m k hG hS hE
    simp only [scanE, hy', e, Option.map_some] at hs
    rw [ite_eq_left (by omega), Option.some.injEq] at hs
    rw [← hs]
    exact fin_next hk e2 S g (cl_of_p1 hg).2.2 h4r hb (fun h => by cases h) hRr (by omega)

/-- The first frame of an epoch, in cells. -/
theorem grow_first (T : List Grp) (hT : Grow.Good T) (y : List Bool) (g : XF) (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) :
    g.gs = [(1, 2)] ∧ g.y = false :: ([false, true, false, false, true, false] ++ (cells T ++ y) ++ [false, false, false, false]) := by
  have hpass : ∀ x ∈ T.reverse, isPass x = true := fun x hx =>
    List.all_eq_true.mp (show toks.all isPass = true by decide) x (hT x (List.mem_reverse.mp hx))
  have hd : (T.reverse ++ [(1, 4)]).dropWhile isPass = [(1, 4)] := by
    rw [List.dropWhile_append_of_pos hpass]; rfl
  have ht : (T.reverse ++ [(1, 4)]).takeWhile isPass = T.reverse := by
    rw [List.takeWhile_append_of_pos hpass]; simp [isPass]
  have h1 := spass_ovf ⟨T.reverse ++ [(1, 4)], y⟩ 4 hd
  have h2 := spass_ovf ⟨[(1, 1)], zrun 1 ++ (cvList T.reverse ++ y)⟩ 1 rfl
  have hc : cvList T.reverse = cells T := by simp [cvList, cells]
  simp only [ht] at h1
  simp only [overflowX, show ¬ (4 : Nat) = 1 by decide, ite_false, show 4 ≤ 4 ∧ 4 % 3 = 1 by decide, and_self, ite_true] at h1
  simp only [show List.takeWhile isPass [(1, 1)] = [] by rfl, overflowX, ite_true] at h2
  have h3 : ∀ X : List Bool, spass ⟨[], [false, false, true, false, true] ++ (cvList [] ++ (zrun 1 ++ X))⟩ =
      some ⟨[(1, 2)], false :: ([false, true, false, false, true, false] ++ X ++ [false, false, false, false])⟩ := by
    intro X
    simp [spass, core, turn, splitLast, scanE, pad, scan, cvList, repw, Z6]
  simp only [post, h1, Option.bind_some, show ¬ ([(1, 1)] : List Grp) = [] by simp, ite_false, h2, h3, Option.some.injEq] at hg
  rw [← hg, hc]
  exact ⟨rfl, rfl⟩

/-- The first frame after an overflow at `1.4`, `T` (farthest first), over a used-up tape. -/
theorem fr_start (T : List Grp) (hT : Grow.Good T) (y : List Bool) (hu : usd y = true) (g : XF)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) : ∃ m k, g.gs = [(1, 2)] ∧
      pad g.y = repw 0 [false, true] ++ false :: ([false, true, false, false, true, false] ++ rst T m (k + 8)) := by
  obtain ⟨m, k, hy⟩ : ∃ m k, y = repw m Z4 ++ zs k := by
    clear hg
    suffices ∀ n (y : List Bool), y.length ≤ n → usd y = true → ∃ m k, y = repw m Z4 ++ zs k from this _ y (Nat.le_refl _) hu
    intro n
    induction n with
    | zero => intro y hy _; exact ⟨0, 0, List.length_eq_zero_iff.1 (Nat.le_zero.1 hy)⟩
    | succ n ih =>
      intro y hy h
      unfold usd at h
      split at h
      · rename_i w
        obtain ⟨m, k, e⟩ := ih w (by simp at hy; omega) h
        exact ⟨m + 1, k, by rw [repw_cons, e]; rfl⟩
      · have := zs_app y h 0
        exact ⟨0, y.length, by simpa [zs, repw] using this⟩
  obtain ⟨hgs, hgy⟩ := grow_first T hT y g hg
  refine ⟨m, k, hgs, ?_⟩
  have : zs (k + 8) = zs k ++ [false, false, false, false] ++ [false, false, false, false] := by
    simp only [show [false, false, false, false] = zs 4 from rfl]
    simp only [zs, List.replicate_append_replicate]
  rw [hgy, hy, rst, this]; simp [pad, repw, List.append_assoc]

theorem fm_start (T : List Grp) (hT : Grow.Good T) (y : List Bool) (hu : usd y = true) (g : XF)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) : Fm (tot sI 0 T) g := by
  obtain ⟨m, k, hgs, hy⟩ := fr_start T hT y hu g hg
  exact ⟨0, T, m, k + 8, 0, [false, true, false, false, true, false], 1, 0, 0, by decide +kernel, hy, ⟨by omega, by simp, by simp,
    fun _ => by omega⟩, hT, by rw [hgs]; rfl, by rw [hgs]; rfl, by rw [hgs]; exact ⟨Or.inl rfl, trivial⟩,
    by rw [hgs]; exact Nat.le_refl _, by omega, Or.inr (Or.inl ⟨rfl, fun p r h => by rw [hgs] at h; simp at h⟩)⟩

theorem fm_all {C : Int} : ∀ (j : Nat) (g f : XF), Fm C g → sIter j g = some f →
    (∀ i h, i < j → sIter i g = some h → ¬ Ovf h) → Fm C f := by
  intro j
  induction j with
  | zero => intro g f h e _; cases e; exact h
  | succ j ih =>
    intro g f h e hn
    rw [sIter_snoc] at e
    cases e1 : sIter j g with
    | none => rw [e1] at e; cases e
    | some f1 =>
      rw [e1] at e
      exact fm_step (ih g f1 h e1 fun i x hi => hn i x (by omega)) (hn j f1 (by omega) e1) e

theorem tot_inner : ∀ (l l' : Nat) (T : List Grp), (l = 0 ↔ l' = 0) → tot sI l T = inner l' T
  | _, _, [], _ => rfl
  | l, l', t :: T, h => by
    have := tot_inner (sI l t).1 (cls t) T (by unfold sI cls W; split <;> (try split) <;> simp)
    simp only [tot, inner, this]; simp only [sI, ins, ne_eq, h]

theorem tot_nonneg : ∀ (l : Nat) (T : List Grp), 0 ≤ tot sI l T
  | _, [] => Int.le_refl _
  | l, t :: T => by
    have := tot_nonneg (sI l t).1 T
    have : 0 ≤ (sI l t).2 := by unfold sI ins; simp only; split <;> decide
    simp only [tot]; omega

/-- **Every run is bounded by the size beyond it.** At every pass from an overflow with the groups `1.4`, `T` (farthest
first) up to the next overflow, including that frame: `r` W's in a row with the groups `L` beyond them satisfy
`r + up L + 2 ≤ 5 * 2 ^ (cap L + n + 1)`, `n` the number of a's and d's inside clusters of `T`. -/
theorem run_bound (T : List Grp) (hT : Grow.Good T) (y : List Bool) (hu : usd y = true) (g f : XF) (j : Nat)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) (A L : List Grp) (r : Nat) (hL : L ≠ []) (hr : 1 ≤ r)
    (he : f.gs = A ++ List.replicate r W ++ L) : (r : Int) + up L + 2 ≤ 5 * 2 ^ (cap L + (inner 0 T).toNat + 1) := by
  obtain ⟨N, T', m, k, p, b, fr, l, h, hl, -, -, -, -, -, hR, -, hc, -⟩ := fm_all j g f (fm_start T hT y hu g hg) hj hn
  have hrw := look_row hl
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hrw
  have h0 := tot_nonneg l T'
  rw [tot_inner 0 0 T Iff.rfl] at hc
  rw [he] at hR
  have := R_run A r 0 L hL hr hR
  have := pow_mono (show cap L + N ≤ cap L + (inner 0 T).toNat + 1 by omega)
  omega

end U89727.Runs
