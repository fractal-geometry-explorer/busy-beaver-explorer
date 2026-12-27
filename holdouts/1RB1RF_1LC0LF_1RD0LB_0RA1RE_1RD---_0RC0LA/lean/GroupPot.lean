import Close
import Clock

/-!
# A potential for every group list, not only counter tokens

`Clock.lean` and `Value.lean` bound the time until a carry leaves a body of counter tokens.  While an epoch reads the
old tape, other groups appear (`5.1`, `6.2`, `7.4`, `8.3`, ...), and near the far end `3.3`, `2.4`, `3.6`.  Here each
group `p.q` with `2 ≤ p ≤ 9`, `1 ≤ q ≤ 12` is a map `x ↦ 2 ^ dg * x + bg`: `dg` counts the digits hidden in it and `bg`
is a table (`py/race_cert.py` computes it).  The far group `1.q` is a constant, 0 for `1.4`.  `pot` composes the maps
from the far end to the head.

* `pot_core`: a pass whose carry turns inside the groups lowers `pot` by at most one, as long as it is at least 1.  A
  turn at `3.1`, `4.1`, `6.1` or `7.1` needs potential at least 1 in the groups beyond it; the constants of these four
  groups are at most 0, which gives that.
* `pot_ovf`: at an overflow `pot ≤ 0`.  So while `pot ≥ 1` there is no overflow (`no_ovf`).
* `pot_read`: groups written in front never bring a potential of at least 1 down.  `spass_pot` puts these together for
  a pass over any old tape, except when the front group itself is `p.1` and turns the carry at the end.

All local inequalities are linear and checked by `decide` over the table.
-/

namespace U89727.GroupPot

open TM U89727

/-- The digits hidden in a group. -/
def dg (g : Grp) : Nat :=
  if g.2 = 1 then (g.1 + 1) / 3
  else if g.2 % 3 = 0 then g.2 / 3 - 1 + (g.1 - 1) / 3
  else if g.2 % 3 = 1 then g.2 / 3 - 1 + g.1 / 3
  else g.2 / 3 + (g.1 - 2) / 3

def tbl : List (List Int) :=
  [[1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 0, 0, 8],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 0, 0, -2, 0, 0, -4, 0, 0, -8, 0],
   [-1, -1, -1, 0, -2, -2, 0, -4, -4, 0, -8, -8, 0],
   [-1, -1, -1, -2, -2, -2, -4, -4, -4, -8, -8, -8, -16],
   [-1, -1, -3, -2, -2, -6, -4, -4, -12, -8, -8, -24, -16],
   [-5, -3, -3, -2, -6, -6, -4, -12, -12, -8, -24, -24, -16],
   [-5, -3, -3, -6, -6, -6, -12, -12, -12, -24, -24, -24, -48],
   [-5, -3, -7, -6, -6, -14, -12, -12, -28, -24, -24, -56, -48]]

def bg (g : Grp) : Int := (tbl.getD (g.1 - 2) []).getD (g.2 - 1) 0

/-- The far group `1.q`: the carries it still takes. -/
def far (q : Nat) : Int := if q % 3 = 0 then 2 ^ (q / 3 - 1) else if q % 3 = 1 then 0 else 2 ^ (q / 3 + 1)

/-- The potential of a group list, nearest group first. -/
def pot : List Grp → Int
  | [] => 0
  | g :: t => if g.1 = 1 then far g.2 else 2 ^ dg g * pot t + bg g

/-- The map of a list of groups without a far group, as (digits, constant). -/
def lin : List Grp → Nat × Int
  | [] => (0, 0)
  | g :: t => (dg g + (lin t).1, 2 ^ dg g * (lin t).2 + bg g)

theorem pot_append : ∀ (l r : List Grp), (∀ g ∈ l, g.1 ≠ 1) → pot (l ++ r) = 2 ^ (lin l).1 * pot r + (lin l).2
  | [], r, _ => by simp [lin]
  | g :: t, r, h => by
    have h1 := h g (List.mem_cons_self ..)
    have ih := pot_append t r (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, pot, ite_eq_right h1, lin, ih, Int.pow_add, Int.mul_add, Int.mul_assoc, Int.add_assoc]

/-- The groups of the table, and the far groups. -/
def inT (g : Grp) : Bool := decide (2 ≤ g.1) && decide (g.1 ≤ 9) && decide (1 ≤ g.2) && decide (g.2 ≤ 12)
def isFar (g : Grp) : Bool := decide (g.1 = 1) && decide (2 ≤ g.2) && decide (g.2 ≤ 12)

def table : List Grp := (List.range 8).flatMap fun p => (List.range 12).map fun q => (p + 2, q + 1)

theorem mem_table {g : Grp} (h : inT g = true) : g ∈ table := by
  obtain ⟨p, q⟩ := g
  simp only [inT, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [table, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨p - 2, by omega, q - 1, by omega, by omega, by omega⟩

/-! ## The local inequalities, over the table -/

/-- `2 ^ d * x + b` loses at most one against `2 ^ d' * (x - 1) + b'`. -/
def okPass (g : Grp) : Bool :=
  !isPass g || ((Rs g).all (fun x => x.1 != 1) && (lin (Rs g)).1 == dg g && decide (bg g ≤ (lin (Rs g)).2 + 1 - 2 ^ dg g))

def cturn (g : Grp) : List Grp := List.replicate ((g.2 - 4) / 3) (2, 1) ++ [(g.1 + 1, 3)]

def okC (g : Grp) : Bool :=
  !(decide (4 ≤ g.2) && g.2 % 3 == 1) ||
    ((cturn g).all (fun x => x.1 != 1) && (lin (cturn g)).1 == dg g && decide (bg g ≤ (lin (cturn g)).2 + 1))

/-- A pass over `g` that turns at `(P-1).1`: the constants for `x ≥ 0` (`P = 3, 6, 9`) or for `x ≥ 1`. -/
def okE (g : Grp) (P : Nat) : Bool :=
  !isPass g || ((MRs g P).all (fun x => x.1 != 1) && decide ((lin [g, (P - 1, 1)]).1 ≤ (lin (MRs g P)).1) &&
    if P % 3 = 0 then decide ((lin [g, (P - 1, 1)]).2 ≤ (lin (MRs g P)).2 + 1)
    else decide (2 ^ (lin [g, (P - 1, 1)]).1 + (lin [g, (P - 1, 1)]).2 ≤ 2 ^ (lin (MRs g P)).1 + (lin (MRs g P)).2 + 1))

theorem all_pass : table.all okPass = true := by decide +kernel
theorem all_C : table.all okC = true := by decide +kernel
theorem all_E : (table.all fun g => (List.range 8).all fun P => okE g (P + 3)) = true := by decide +kernel
/-- Signs: `bg ≤ 0` for passing groups, `bg ≤ 2 ^ dg` and `1 ≤ 2 ^ dg + bg` for all. -/
theorem all_sign : (table.all fun g => (!isPass g || decide (bg g ≤ 0)) && decide (bg g ≤ 2 ^ dg g) &&
    decide (1 ≤ 2 ^ dg g + bg g)) = true := by decide +kernel
/-- The far group after a pass over everything. -/
theorem all_far : ((List.range 11).all fun q => !isPass (1, q + 2) ||
    decide (far (q + 2) ≤ pot (MRs (1, q + 2) 1) + 1)) = true := by decide +kernel

theorem pow_pos' (n : Nat) : (1 : Int) ≤ 2 ^ n := by
  have : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  omega

theorem pow_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := Int.mul_le_mul_of_nonneg_left (pow_pos' k) (show (0 : Int) ≤ 2 ^ a by have := pow_pos' a; omega)
  rw [Int.pow_add]; omega

theorem sign {g : Grp} (h : inT g = true) :
    (isPass g = true → bg g ≤ 0) ∧ bg g ≤ 2 ^ dg g ∧ 1 ≤ 2 ^ dg g + bg g := by
  have := List.all_eq_true.mp all_sign g (mem_table h)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  exact ⟨fun hp => by rcases this.1.1 with h | h; · rw [hp] at h; cases h
                      · exact h, this.1.2, this.2⟩

/-- The constants that give potential at least 1 beyond a turn at `p.1`, `p` not 2, 5, 8. -/
theorem all_deep : ((List.range 8).all fun p => (p + 2) % 3 = 2 || decide (bg (p + 2, 1) ≤ 0)) = true := by decide +kernel

theorem ne_one {g : Grp} (h : inT g = true) : g.1 ≠ 1 := by
  simp only [inT, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- A map of the table keeps `x ≤ 0` at `≤ 0` when the group passes, and `y ≥ 1` needs `x ≥ 0`. -/
theorem map_neg {g : Grp} (h : inT g = true) (hp : isPass g = true) {x : Int} (hx : x ≤ 0) : 2 ^ dg g * x + bg g ≤ 0 := by
  have h1 := (sign h).1 hp
  have h2 : (2 : Int) ^ dg g * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by have := pow_pos' (dg g); omega) hx
  omega

theorem map_one {g : Grp} (h : inT g = true) {x : Int} (hy : 1 ≤ 2 ^ dg g * x + bg g) : 0 ≤ x := by
  have h1 := (sign h).2.1
  refine Int.not_lt.mp fun hx => ?_
  have h2 : (2 : Int) ^ dg g * x ≤ 2 ^ dg g * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by have := pow_pos' (dg g); omega)
  omega

/-! ## Whole lists -/

/-- A list of table groups that ends with a far group. -/
def Good : List Grp → Prop
  | [] => False
  | [g] => isFar g = true
  | g :: h :: t => inT g = true ∧ Good (h :: t)

theorem Good.cases {g : Grp} {t : List Grp} (h : Good (g :: t)) :
    (t = [] ∧ isFar g = true) ∨ (inT g = true ∧ Good t) := by
  cases t with
  | nil => exact Or.inl ⟨rfl, h⟩
  | cons x t => exact Or.inr h

theorem turn_inr {L r : List Grp} {P : Nat} (h : turn L = some (.inr (P, r))) :
    (L = [] ∧ P = 1 ∧ r = []) ∨ ∃ p, L = (p, 1) :: r ∧ 2 ≤ p ∧ P = p + 1 := by
  match L, h with
  | [], h => simp only [turn, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  | (p, q) :: t, h =>
    simp only [turn] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨hp, rfl⟩ := hc
      exact Or.inr ⟨p, by rw [h.2], hp, h.1.symm⟩
    · split at h <;> simp at h

/-- What a pass does when the group in front passes: either the rest makes the pass, or it turns right there. -/
theorem core_split (g : Grp) (L o : List Grp) (hg : isPass g = true) (h : core (g :: L) = some o) :
    (∃ o', core L = some o' ∧ o = Rs g ++ o') ∨ (L = [] ∧ o = MRs g 1) ∨
      (∃ p r, L = (p, 1) :: r ∧ 2 ≤ p ∧ o = MRs g (p + 1) ++ r) := by
  cases hL : core L with
  | some o' =>
    have := Clock.core_cons g L o' hg hL
    rw [h, Option.some.injEq] at this
    exact Or.inl ⟨o', rfl, this⟩
  | none =>
    refine Or.inr ?_
    cases ht : turn (L.dropWhile isPass) with
    | none =>
      simp only [core, Clock.dropWhile_cons_pass L hg, ht] at h; cases h
    | some x =>
      cases x with
      | inl out => simp only [core, ht] at hL; cases hL
      | inr Pr =>
        obtain ⟨P, r⟩ := Pr
        have he := core_none_inr hL ht
        have hd : L.dropWhile isPass = L := by
          have := List.takeWhile_append_dropWhile (p := isPass) (l := L)
          rwa [he, List.nil_append] at this
        simp only [core, Clock.takeWhile_cons_pass L hg, Clock.dropWhile_cons_pass L hg, ht, he, splitLast,
          Option.some.injEq, List.flatMap_nil, List.nil_append] at h
        rw [hd] at ht
        rcases turn_inr ht with ⟨rfl, rfl, rfl⟩ | ⟨p, rfl, hp, rfl⟩
        · exact Or.inl ⟨rfl, by rw [← h, List.append_nil]⟩
        · exact Or.inr ⟨p, r, rfl, hp, h.symm⟩

/-- When the group in front turns the carry in state C. -/
theorem core_nonpass {g : Grp} {t o : List Grp} (hp : isPass g = false) (h : core (g :: t) = some o) :
    o = cturn g ++ t ∧ 4 ≤ g.2 ∧ g.2 % 3 = 1 := by
  obtain ⟨p, q⟩ := g
  simp only [core, List.takeWhile_cons, List.dropWhile_cons, hp, Bool.false_eq_true, ite_false, turn] at h
  split at h
  · cases h
  · rename_i out hh
    split at hh
    · simp at hh
    · split at hh
      · rename_i hc
        simp only [Option.some.injEq, Sum.inl.injEq] at hh h
        exact ⟨by rw [← h, ← hh]; simp [cturn], hc.2.1, hc.2.2⟩
      · simp at hh
  · simp [splitLast] at h

theorem ne_of_all {l : List Grp} (h : l.all (fun x => x.1 != 1) = true) : ∀ g ∈ l, g.1 ≠ 1 := fun g hg => by
  have := List.all_eq_true.mp h g hg; simpa using this

theorem mul_mono {A x y : Int} (hA : 1 ≤ A) (h : x ≤ y) : A * x ≤ A * y :=
  Int.mul_le_mul_of_nonneg_left h (by omega)

/-- **A pass lowers the potential by at most one**, for every list of table groups. -/
theorem pot_core : ∀ (gs o : List Grp), Good gs → 1 ≤ pot gs → core gs = some o → pot gs - 1 ≤ pot o
  | [], _, h, _, _ => h.elim
  | g :: t, o, hG, h1, h => by
    rcases hG.cases with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · -- the far group alone
      obtain ⟨p, q⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hq⟩, hq'⟩ := hf
      by_cases hp : isPass (1, q) = true
      · rcases core_split _ _ _ hp h with ⟨o', ho, -⟩ | ⟨-, rfl⟩ | ⟨p, r, hh, -⟩
        · simp [core, turn, splitLast] at ho
        · have := List.all_eq_true.mp all_far (q - 2) (List.mem_range.mpr (by omega))
          rw [show q - 2 + 2 = q by omega, hp] at this
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
          simp only [pot, ite_true]; omega
        · cases hh
      · have hp' : isPass (1, q) = false := by simpa using hp
        simp [core, hp', turn] at h
    · have hne := ne_one hT
      have hA := pow_pos' (dg g)
      have hpot : pot (g :: t) = 2 ^ dg g * pot t + bg g := by simp only [pot, ite_eq_right hne]
      rw [hpot] at h1 ⊢
      by_cases hp : isPass g = true
      · have ht1 : 1 ≤ pot t := by
          refine Int.not_lt.mp fun hx => ?_
          have := map_neg hT hp (x := pot t) (by omega); omega
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · have ih := pot_core t o' hGt ht1 ho
          have hc := List.all_eq_true.mp all_pass g (mem_table hT)
          simp only [okPass, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rw [pot_append _ _ (ne_of_all hc.1.1), hc.1.2]
          have := mul_mono hA ih
          rw [Int.mul_sub] at this
          omega
        · exact hGt.elim
        · have hT2 : inT (p, 1) = true := by
            rcases hGt.cases with ⟨-, hf⟩ | ⟨h2, -⟩
            · simp [isFar] at hf
            · exact h2
          have hp9 : p ≤ 9 := by simp only [inT, Bool.and_eq_true, decide_eq_true_eq] at hT2; omega
          have hpt : pot ((p, 1) :: r) = 2 ^ dg (p, 1) * pot r + bg (p, 1) := by
            simp only [pot, ite_eq_right (ne_one hT2)]
          rw [hpt] at ht1 h1 ⊢
          have hr0 := map_one hT2 ht1
          have hc := List.all_eq_true.mp (List.all_eq_true.mp all_E g (mem_table hT)) (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega] at hc
          simp only [okE, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
          rw [pot_append _ _ (ne_of_all hc1)]
          have e1 : 2 ^ dg g * (2 ^ dg (p, 1) * pot r + bg (p, 1)) + bg g =
              2 ^ (lin [g, (p + 1 - 1, 1)]).1 * pot r + (lin [g, (p + 1 - 1, 1)]).2 := by
            simp only [lin, Nat.add_sub_cancel, Int.pow_add, Int.mul_add, Int.mul_assoc, Int.add_assoc, Nat.add_zero, Int.mul_zero,
              Int.zero_add]
          rw [e1]
          have hle : (2 : Int) ^ (lin [g, (p + 1 - 1, 1)]).1 ≤ 2 ^ (lin (MRs g (p + 1))).1 :=
            pow_mono hc2
          split at hc3
          · simp only [decide_eq_true_eq] at hc3
            have := Int.mul_le_mul_of_nonneg_right hle hr0
            omega
          · rename_i hP
            simp only [decide_eq_true_eq] at hc3
            have hb := List.all_eq_true.mp all_deep (p - 2) (List.mem_range.mpr (by omega))
            rw [show p - 2 + 2 = p by omega] at hb
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
            have hb : bg (p, 1) ≤ 0 := by omega
            have hr1 : 1 ≤ pot r := by
              refine Int.not_lt.mp fun hx => ?_
              rw [show pot r = 0 by omega, Int.mul_zero] at ht1
              omega
            have := Int.mul_le_mul_of_nonneg_right hle (show 0 ≤ pot r - 1 by omega)
            rw [Int.mul_sub, Int.mul_sub] at this
            omega
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        have hc := List.all_eq_true.mp all_C g (mem_table hT)
        simp only [okC, hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hc
        rw [pot_append _ _ (ne_of_all hc.1.1), hc.1.2]
        omega

/-- **At an overflow the potential is at most 0.** -/
theorem pot_ovf : ∀ (gs : List Grp) (q : Nat), Good gs → gs.dropWhile isPass = [(1, q)] → pot gs ≤ 0
  | [], _, h, _ => h.elim
  | g :: t, q, hG, h => by
    by_cases hp : isPass g = true
    · rw [Clock.dropWhile_cons_pass t hp] at h
      rcases hG.cases with ⟨rfl, -⟩ | ⟨hT, hGt⟩
      · simp at h
      · have := map_neg hT hp (pot_ovf t q hGt h)
        simpa only [pot, ite_eq_right (ne_one hT)] using this
    · have hp' : isPass g = false := by simpa using hp
      simp only [List.dropWhile_cons, hp', Bool.false_eq_true, ite_false, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases hG.cases with ⟨-, hf⟩ | ⟨hT, -⟩
      · simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
        have hq3 : q % 3 = 1 := by simp [isPass] at hp'; omega
        simp [pot, far, hq3]
      · simp [inT] at hT

/-- While the potential is at least 1 there is no overflow. -/
theorem no_ovf (f : XF) (hG : Good f.gs) (h : 1 ≤ pot f.gs) : ¬ Ovf f := fun ⟨q, hq⟩ => by
  have := pot_ovf f.gs q hG hq; omega

/-- **Groups written in front never bring a potential of at least 1 down.** -/
theorem pot_read : ∀ (acc r : List Grp), (∀ g ∈ acc, inT g = true) → 1 ≤ pot r → pot r ≤ pot (acc ++ r)
  | [], _, _, _ => Int.le_refl _
  | g :: t, r, h, hr => by
    have ih := pot_read t r (fun x hx => h x (List.mem_cons_of_mem _ hx)) hr
    have hT := h g (List.mem_cons_self ..)
    simp only [List.cons_append, pot, ite_eq_right (ne_one hT)]
    have h1 := (sign hT).2.2
    have h2 := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ pot (t ++ r) by omega) (show (0 : Int) ≤ 2 ^ dg g - 1 by
      have := pow_pos' (dg g); omega)
    rw [Int.sub_mul, Int.sub_mul] at h2
    omega

/-- **One pass over the old tape with a carry that turns inside the groups**: the potential drops by at most one,
whatever groups of the table the end reads. -/
theorem spass_pot (f f' : XF) (o : List Grp) (hG : Good f.gs) (h2 : 2 ≤ pot f.gs)
    (hc : core f.gs = some o) (h : spass f = some f')
    (hr : ∀ t r, pad f.y = false :: t → scan 2 0 [] t = some r → ∀ g ∈ r.1, inT g = true) :
    pot f.gs - 1 ≤ pot f'.gs := by
  have h1 := pot_core f.gs o hG (by omega) hc
  simp only [spass, hc, scanC] at h
  split at h
  · rename_i t ht
    rw [Option.map_eq_some_iff] at h
    obtain ⟨r, hs, rfl⟩ := h
    have := pot_read r.1 o (hr t r ht hs) (by omega)
    simp only; omega
  · cases h

end U89727.GroupPot
