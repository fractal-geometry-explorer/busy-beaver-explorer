import Code

/-!
# What the groups can still count, from below, with nothing lost at a `3.3`

`lo` is a lower potential with the same slopes as the size: a group with size `c` doubles it `c` times.  (`GroupPot.pot` counts
digits only, so it loses half at every `3.3`.)

* `lo_core`: a pass that turns inside the groups lowers `lo` by at most one, as long as `lo ≥ 1`.
* `lo_ovf`: at an overflow `lo ≤ 0`.  So `lo` is a lower bound for the passes that are left, and `Runs.up` is an upper bound.
* `lo_far`: `lo (a ++ L) ≥ 2 ^ cap a * (lo L - 4) + 4`.  So if the groups `L` at the far end can still take 5 carries, then
  the groups in front of them, whatever they are, can take at least 2 to their size.
* `gap`: `up` and `lo` differ by at most a constant times 2 to the size.
-/

namespace U89727.Lower

open TM U89727 GroupPot ReadCert Grow Runs

def loT : List (List Int) :=
  [[0, 0, 0, 1, -1, -1, 1, -3, -3, 1, -7, -7],
   [-2, 0, 0, -1, -1, -1, -3, -3, -3, -7, -7, -7],
   [-4, 0, -2, -1, -1, -5, -3, -3, -11, -7, -7, -23],
   [-4, -2, -2, -1, -5, -5, -3, -11, -11, -7, -23, -23],
   [-6, -2, -2, -5, -5, -5, -11, -11, -11, -23, -23, -23],
   [-12, -2, -6, -5, -5, -13, -11, -11, -27, -23, -23, -55],
   [0, -6, -6, -5, -13, -13, -11, -27, -27, -23, -55, -55],
   [0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def lb (g : Grp) : Int := (loT.getD (g.1 - 2) []).getD (g.2 - 1) 0

/-- How many carries can still pass, at least. -/
def lo : List Grp → Int
  | [] => 0
  | g :: t => if g.1 = 1 then 4 - g.2 else 2 ^ cp g * lo t + lb g

def ll : List Grp → Nat × Int
  | [] => (0, 0)
  | g :: t => (cp g + (ll t).1, 2 ^ cp g * (ll t).2 + lb g)

theorem lo_append : ∀ (a t : List Grp), a.all cl = true → lo (a ++ t) = 2 ^ (ll a).1 * lo t + (ll a).2
  | [], t, _ => by simp [ll]
  | g :: a, t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := cl_two h.1
    simp only [List.cons_append, lo, show ¬ g.1 = 1 by omega, ite_false, lo_append a t h.2, ll, Int.pow_add, Int.mul_add,
      Int.mul_assoc, Int.add_assoc]

theorem ll_cap : ∀ a : List Grp, (ll a).1 = cap a
  | [] => rfl
  | g :: a => by simp only [ll, cap, ll_cap a]

def okL (g : Grp) : Bool :=
  !cl g || (decide (-4 * (2 ^ cp g - 1) ≤ lb g) && decide (lb g ≤ 2 ^ cp g) &&
    if isPass g then decide (lb g ≤ 0) && decide (cp g ≤ (ll (Rs g)).1) && decide (2 ^ cp g + lb g ≤ (ll (Rs g)).2 + 1) &&
      (List.range 6).all fun P => decide ((ll [g, (P + 2, 1)]).1 ≤ (ll (MRs g (P + 3))).1) &&
        decide ((ll [g, (P + 2, 1)]).2 ≤ (ll (MRs g (P + 3))).2 + 1)
    else !(decide (4 ≤ g.2) && g.2 % 3 == 1) ||
      (decide (cp g ≤ (ll (cturn g)).1) && decide (lb g ≤ (ll (cturn g)).2 + 1)))

theorem all_L : table.all okL = true := by decide +kernel

theorem L_of {g : Grp} (h : cl g = true) : okL g = true := List.all_eq_true.mp all_L g (mem_table (cl_inT h))

theorem L_basic {g : Grp} (h : cl g = true) : -4 * (2 ^ cp g - 1) ≤ lb g ∧ lb g ≤ 2 ^ cp g := by
  have := L_of h
  simp only [okL, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem L_pass {g : Grp} (h : cl g = true) (hp : isPass g = true) : lb g ≤ 0 ∧ cp g ≤ (ll (Rs g)).1 ∧
    2 ^ cp g + lb g ≤ (ll (Rs g)).2 + 1 := by
  have := L_of h
  simp only [okL, h, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, ite_true, decide_eq_true_eq] at this
  exact ⟨this.2.1.1.1, this.2.1.1.2, this.2.1.2⟩

theorem L_turn {g : Grp} (h : cl g = true) (hp : isPass g = true) {p : Nat} (hp2 : 2 ≤ p) (hp7 : p ≤ 7) :
    (ll [g, (p, 1)]).1 ≤ (ll (MRs g (p + 1))).1 ∧ (ll [g, (p, 1)]).2 ≤ (ll (MRs g (p + 1))).2 + 1 := by
  have := L_of h
  simp only [okL, h, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, ite_true] at this
  have := List.all_eq_true.mp this.2.2 (p - 2) (List.mem_range.mpr (by omega))
  rw [show p - 2 + 3 = p + 1 by omega, show p - 2 + 2 = p by omega] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem L_C {g : Grp} (h : cl g = true) (hp : isPass g = false) (h4 : 4 ≤ g.2) (h3 : g.2 % 3 = 1) :
    cp g ≤ (ll (cturn g)).1 ∧ lb g ≤ (ll (cturn g)).2 + 1 := by
  have := L_of h
  simp only [okL, h, hp, h4, h3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.false_eq_true, ite_false, decide_eq_true_eq] at this
  exact this.2

/-- `2 ^ c * x + b ≥ 1` with `b ≤ 2 ^ c` needs `x ≥ 0`, and with `b ≤ 0` it needs `x ≥ 1`. -/
theorem need0 {c : Nat} {x b : Int} (hb : b ≤ 2 ^ c) (h : 1 ≤ 2 ^ c * x + b) : 0 ≤ x := by
  refine Int.not_lt.mp fun hx => ?_
  have := Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) (Int.le_of_lt (pow_pos' c))
  omega
theorem need1 {c : Nat} {x b : Int} (hb : b ≤ 0) (h : 1 ≤ 2 ^ c * x + b) : 1 ≤ x := by
  refine Int.not_lt.mp fun hx => ?_
  have := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (Int.le_of_lt (pow_pos' c))
  omega

/-- **A pass lowers `lo` by at most one.** -/
theorem lo_core : ∀ gs o : List Grp, gc gs = true → far4 gs = true → 1 ≤ lo gs → core gs = some o → lo gs - 1 ≤ lo o
  | [], _, h, _, _, _ => by simp [gc] at h
  | g :: t, o, hG, h4, h1, h => by
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4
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
      have hA := pow_pos' (cp g)
      have hl : lo (g :: t) = 2 ^ cp g * lo t + lb g := by simp only [lo, hne, ite_false]
      rw [hl] at h1 ⊢
      have hcl := List.all_eq_true.mp all_cl g (mem_table (cl_inT hT))
      by_cases hp : isPass g = true
      · simp only [okCl, hT, hp, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true] at hcl
        obtain ⟨b0, c1, c2⟩ := L_pass hT hp
        have ht := need1 b0 h1
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · have ih := lo_core t o' hGt h4.2 ht ho
          rw [lo_append _ _ hcl.1]
          have e1 := Int.mul_le_mul_of_nonneg_right (pow_mono c1) (show 0 ≤ lo t - 1 by omega)
          have e2 := Int.mul_le_mul_of_nonneg_left ih (Int.le_of_lt (pow_pos' (ll (Rs g)).1))
          rw [Int.mul_sub, Int.mul_one] at e1
          omega
        · simp [gc] at hGt
        · obtain ⟨h2, hp7, h3⟩ := cl_of_p1 hGt
          have hm := List.all_eq_true.mp hcl.2 (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega] at hm
          obtain ⟨c3, c4⟩ := L_turn hT hp hp2 hp7
          have hr : 0 ≤ lo r := by
            rw [show lo ((p, 1) :: r) = 2 ^ cp (p, 1) * lo r + lb (p, 1) by simp only [lo, show ¬ p = 1 by omega, ite_false]] at ht
            exact need0 (L_basic h2).2 ht
          have e : 2 ^ cp g * lo ((p, 1) :: r) + lb g = 2 ^ (ll [g, (p, 1)]).1 * lo r + (ll [g, (p, 1)]).2 := by
            rw [← hl]; exact lo_append [g, (p, 1)] r (by simp [hT, h2])
          rw [e, lo_append _ _ hm]
          have := Int.mul_le_mul_of_nonneg_right (pow_mono c3) hr
          omega
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        simp only [okCl, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false] at hcl
        obtain ⟨c1, c2⟩ := L_C hT hp' hq4 hq3
        rw [lo_append _ _ hcl]
        have := Int.mul_le_mul_of_nonneg_right (pow_mono c1) (need0 (L_basic hT).2 h1)
        omega

/-- **At an overflow `lo ≤ 0`.** -/
theorem lo_ovf : ∀ gs : List Grp, gc gs = true → far4 gs = true → (∃ q, gs.dropWhile isPass = [(1, q)]) → lo gs ≤ 0
  | [], h, _, _ => by simp [gc] at h
  | g :: t, hG, h4, ⟨q, hq⟩ => by
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases gc_cases hG with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · obtain ⟨p, q'⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, h2⟩, -⟩ := hf
      have h3 : q' = 2 ∨ q' = 3 ∨ q' = 4 := by omega
      rcases h3 with rfl | rfl | rfl
      · simp [isPass] at hq
      · simp [isPass] at hq
      · decide
    · have h2 := cl_two hT
      by_cases hp : isPass g = true
      · rw [List.dropWhile_cons, hp] at hq
        have ih := lo_ovf t hGt h4.2 ⟨q, hq⟩
        have := Int.mul_le_mul_of_nonneg_left ih (Int.le_of_lt (pow_pos' (cp g)))
        have := (L_pass hT hp).1
        simp only [lo, show ¬ g.1 = 1 by omega, ite_false]; omega
      · rw [List.dropWhile_cons, ite_eq_right hp] at hq
        simp only [List.cons.injEq] at hq
        rw [hq.1] at h2; simp at h2

theorem no_ovf {f : XF} (hG : gc f.gs = true) (h4 : far4 f.gs = true) (h : 1 ≤ lo f.gs) : ¬ Ovf f := fun ho => by
  have := lo_ovf f.gs hG h4 ho; omega

/-- **The far end decides.** If the groups `L` can take 5 carries, all in front of them can take at least 2 to its size. -/
theorem lo_far : ∀ (a L : List Grp), a.all cl = true → 2 ^ cap a * (lo L - 4) + 4 ≤ lo (a ++ L)
  | [], L, _ => by simp only [cap, List.nil_append]; omega
  | g :: a, L, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h2 := cl_two h.1
    have ih := Int.mul_le_mul_of_nonneg_left (lo_far a L h.2) (Int.le_of_lt (pow_pos' (cp g)))
    have := (L_basic h.1).1
    simp only [List.cons_append, lo, show ¬ g.1 = 1 by omega, ite_false, cap, Int.pow_add]
    rw [Int.mul_add, ← Int.mul_assoc] at ih
    rw [Int.mul_sub] at this
    omega

theorem lo_big {a L : List Grp} (h : a.all cl = true) (hL : 5 ≤ lo L) : 2 ^ cap a + 4 ≤ lo (a ++ L) := by
  have := lo_far a L h
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ lo L - 4 by omega) (Int.le_of_lt (pow_pos' (cap a)))
  omega

/-- **Together with the upper bound**, what is left is known up to `8 * 2 ^ (size + big)`. -/
theorem gap (a : List Grp) (q : Nat) (ha : a.all cl = true) (hq : 2 ≤ q) (hq4 : q ≤ 4) :
    up (a ++ [(1, q)]) - lo (a ++ [(1, q)]) ≤ 8 * 2 ^ (cap a + big a) := by
  have hf : gc [(1, q)] = true := by
    have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h1 := up_le (a ++ [(1, q)]) (gc_append ha hf) (far4_append ha (by simpa [far4] using hq4))
  have h2 := lo_far a [(1, q)] ha
  have h3 : (2 : Int) ^ cap a ≤ 2 ^ (cap a + big a) := pow_mono (by omega)
  have h5 : cap (a ++ [(1, q)]) = cap a := by simp [cap_append, cap, cp]
  have h6 : big (a ++ [(1, q)]) = big a := by simp [big_append, big, isBig]
  rw [h5, h6] at h1
  have h8 : lo [(1, q)] = 4 - q := by simp [lo]
  have h7 := Int.mul_le_mul_of_nonneg_left (show -4 ≤ lo [(1, q)] - 4 by omega) (Int.le_of_lt (pow_pos' (cap a)))
  omega

end U89727.Lower
