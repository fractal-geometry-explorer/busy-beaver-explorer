import Runs

/-!
# Digits are never lost, and only a cluster ending in `3.3` costs size

A group counts `ex / 3` digits, and a `3.3` besides if `ex % 3 = 2`.  A cluster is a stretch of tokens other than W between
two W's of the old tape.  For every old tape of the usual tokens, at every pass from the moment it is used up to the next
overflow, up to a constant:

* `digits_grow`: there are as many digits as before, and one more for every cluster that does not end in `3.3`.  Nothing is
  ever subtracted.
* `size_grow`: size (digits and `3.3`'s) grows by one for every such cluster; it falls by one only for a cluster that ends in
  `3.3` and for an a or d right after a `3.3`.
* `threes_few`: there are at most as many `3.3`'s as before, less those that end a cluster, and one more for every token with at
  most one W between it and the token before.

So a `3.3` at the end of a cluster is lost, but it costs no digit, and new ones only come from crowded places.
-/

namespace U89727.Laws

open TM U89727 GroupPot ReadCert Grow Runs

/-! ## A weight of groups that no pass lowers -/

def sm (va : Grp → Int) : List Grp → Int
  | [] => 0
  | g :: t => (if g.1 ≤ 1 then 0 else va g) + sm va t

theorem sm_append (va : Grp → Int) : ∀ a b : List Grp, sm va (a ++ b) = sm va a + sm va b
  | [], b => by simp [sm]
  | g :: a, b => by simp only [List.cons_append, sm, sm_append va a b]; omega

def okV (va : Grp → Int) (g : Grp) : Bool :=
  !cl g || if isPass g then decide (va g ≤ sm va (Rs g)) &&
      (List.range 6).all fun P => decide (va g + va (P + 2, 1) ≤ sm va (MRs g (P + 3)))
    else !(decide (4 ≤ g.2) && g.2 % 3 == 1) || decide (va g ≤ sm va (cturn g))
/-- The far group `1.2`, `1.3`. -/
def okF (va : Grp → Int) : Bool := decide (0 ≤ sm va (MRs (1, 2) 1)) && decide (0 ≤ sm va (MRs (1, 3) 1))

theorem sm_core {va : Grp → Int} (hV : table.all (okV va) = true) (hF : okF va = true) : ∀ gs o : List Grp, gc gs = true →
    far4 gs = true → core gs = some o → sm va gs ≤ sm va o
  | [], _, h, _, _ => by simp [gc] at h
  | g :: t, o, hG, h4, h => by
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases gc_cases hG with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · obtain ⟨p, q⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hq⟩, -⟩ := hf
      by_cases hp : isPass (1, q) = true
      · rcases core_split _ _ _ hp h with ⟨o', ho, -⟩ | ⟨-, rfl⟩ | ⟨p, r, hh, -⟩
        · simp [core, turn, splitLast] at ho
        · have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at hF
          have h0 : sm va [(1, q)] = 0 := by simp [sm]
          rcases this with rfl | rfl | rfl
          · rw [h0]; exact hF.1
          · rw [h0]; exact hF.2
          · cases hp
        · cases hh
      · have hp' : isPass (1, q) = false := by simpa using hp
        simp [core, hp', turn] at h
    · have hne : ¬ g.1 ≤ 1 := by have := cl_two hT; omega
      have hc := List.all_eq_true.mp hV g (mem_table (cl_inT hT))
      by_cases hp : isPass g = true
      · simp only [okV, hT, hp, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · have := sm_core hV hF t o' hGt h4.2 ho
          simp only [sm_append, sm, hne, ite_false]; omega
        · simp [gc] at hGt
        · obtain ⟨h2, hp7, -⟩ := cl_of_p1 hGt
          have hm := List.all_eq_true.mp hc.2 (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega, show p - 2 + 2 = p by omega] at hm
          simp only [decide_eq_true_eq] at hm
          simp only [sm_append, sm, hne, show ¬ p ≤ 1 by omega, ite_false]; omega
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        simp only [okV, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false, decide_eq_true_eq] at hc
        simp only [sm_append, sm, hne, ite_false]; omega

/-! ## The three weights and their automata -/

/-- Class 0: two W's or more before, 1: one W, 2: a token other than W and `3.3`, 3: a `3.3`. -/
def nxt (l : Nat) (t : Grp) : Nat := if t = Runs.W then (if 2 ≤ l then 1 else 0) else if t = (3, 3) then 3 else 2
/-- A cluster has just ended, not in `3.3`. -/
def gd (l : Nat) (t : Grp) : Int := if t = Runs.W ∧ l = 2 then 1 else 0
/-- A cluster has just ended in `3.3`. -/
def bd (l : Nat) (t : Grp) : Int := if t = Runs.W ∧ l = 3 then 1 else 0
/-- An a or d right after a `3.3`. -/
def pa (l : Nat) (t : Grp) : Int := if (t = (2, 5) ∨ t = (4, 3)) ∧ l = 3 then 1 else 0
/-- A token with at most one W before it, after another token. -/
def cr (l : Nat) (t : Grp) : Int := if t ≠ Runs.W ∧ l ≠ 0 then 1 else 0

def dgt (g : Grp) : Int := (ex g / 3 : Nat)
def siz (g : Grp) : Int := cp g
/-- `3.3`'s in a group; a `p.1` with `p ≥ 3` may bring one more. -/
def thr (g : Grp) : Int := siz g - dgt g + isBig g

def sD : Aut Int := fun l t => (nxt l t, dgt t + gd l t)
def sS : Aut Int := fun l t => (nxt l t, siz t + gd l t - bd l t - pa l t)
def sT : Aut Int := fun l t => (nxt l t, bd l t - thr t - cr l t)

abbrev Tab := List ((Nat × List Bool × Nat × Nat) × Int)
def lk (tab : Tab) (s : Nat × List Bool × Nat × Nat) : Option Int := (tab.find? fun r => r.1 == s).map (·.2)

def fin (tab : Tab) (va : Grp → Int) (v : Int) (E : Bool) (a : List Grp) (p : Nat) (b : List Bool) (l : Nat) (w : Int) : Bool :=
  !(E && a.isEmpty) && a.all cl && match lk tab (p, b, frt a, l) with
    | some h => decide (h ≤ v + sm va a - w)
    | none => false

def row (tab : Tab) (va : Grp → Int) (st : Aut Int) (k : Int) (s : (Nat × List Bool × Nat × Nat) × Int) : Bool :=
  let y := repw s.1.1 [true, false] ++ s.1.2.1
  let fr := s.1.2.2.1
  (decide (2 ≤ fr) || ck st (fin tab va s.2 false) 60 2 0 [] y s.1.2.2.2 0) &&
  (fr == 1 || ck st (fin tab va (s.2 - va ((if fr = 0 then 2 else fr), 1)) true) 60 (if fr = 0 then 3 else fr + 1) 2 [] y
    s.1.2.2.2 0) && decide (-k ≤ s.2)

/-- The start row, the far rows and all steps are right; `k` is the constant of the law. -/
def okT (tab : Tab) (va : Grp → Int) (st : Aut Int) (k : Int) : Bool :=
  tab.all (row tab va st k) && lk tab (0, [false, true, false, false, true, false], 1, 0) == some 0 && table.all (okV va) && okF va

def tabD : Tab :=
  [((0, [], 1, 10), 1),
   ((0, [], 1, 11), 1),
   ((0, [], 2, 10), 2),
   ((0, [], 2, 11), 2),
   ((0, [], 4, 10), 1),
   ((0, [], 4, 11), 1),
   ((0, [], 5, 10), 2),
   ((0, [], 5, 11), 2),
   ((0, [], 6, 10), 2),
   ((0, [], 6, 11), 2),
   ((0, [false, false, true, false], 1, 3), 1),
   ((0, [false, false, true, false], 2, 1), 1),
   ((0, [false, false, true, false], 4, 0), 1),
   ((0, [false, false, true, false], 4, 1), 0),
   ((0, [false, false, true, false], 5, 1), 1),
   ((0, [false, false, true, false], 6, 1), 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, false, true, false], 1, 0), 0),
   ((0, [false, true, false, false, true, false], 1, 2), 0),
   ((0, [false, true, false, false, true, false], 2, 2), 2),
   ((0, [false, true, false, false, true, false], 4, 2), 1),
   ((0, [false, true, false, false, true, false], 5, 2), 2),
   ((0, [false, true, false, false, true, false], 6, 2), 2),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, true, false, false, true, false], 2, 3), 2),
   ((0, [false, true, false, true, false, false, true, false], 4, 3), 1),
   ((0, [false, true, false, true, false, false, true, false], 5, 3), 2),
   ((0, [false, true, false, true, false, false, true, false], 6, 3), 2),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 6, 2), 1),
   ((2, [], 0, 10), 1),
   ((2, [], 0, 11), 1),
   ((3, [], 1, 10), 1),
   ((3, [], 1, 11), 1),
   ((3, [], 3, 10), 1),
   ((3, [], 3, 11), 1),
   ((3, [], 5, 10), 1),
   ((3, [], 5, 11), 1),
   ((3, [], 6, 10), 1),
   ((3, [], 6, 11), 1),
   ((3, [], 7, 10), 1),
   ((3, [], 7, 11), 1),
   ((3, [false, false, true, false], 1, 0), 1),
   ((3, [false, false, true, false], 3, 0), 1),
   ((3, [false, false, true, false], 5, 0), 1),
   ((3, [false, false, true, false], 6, 0), 1),
   ((3, [false, false, true, false], 7, 0), 1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, false, true, false], 1, 2), 1),
   ((3, [false, true, false, false, true, false], 3, 2), 1),
   ((3, [false, true, false, false, true, false], 5, 2), 1),
   ((3, [false, true, false, false, true, false], 6, 2), 1),
   ((3, [false, true, false, false, true, false], 7, 2), 1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, true, false, false, true, false], 1, 3), 1),
   ((3, [false, true, false, true, false, false, true, false], 3, 3), 1),
   ((3, [false, true, false, true, false, false, true, false], 5, 3), 1),
   ((3, [false, true, false, true, false, false, true, false], 6, 3), 1),
   ((3, [false, true, false, true, false, false, true, false], 7, 3), 1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 7, 2), 0),
   ((4, [], 0, 10), 1),
   ((4, [], 0, 11), 1),
   ((4, [false, false, true, false], 0, 1), 1),
   ((4, [false, false, true, false, false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, false, true, false], 0, 2), 1),
   ((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, true, false, false, true, false], 0, 3), 1),
   ((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, true, false, true, false, false, true, false], 0, 2), 0)]
def tabS : Tab :=
  [((0, [], 1, 10), 1),
   ((0, [], 1, 11), 1),
   ((0, [], 2, 10), 2),
   ((0, [], 2, 11), 2),
   ((0, [], 4, 10), 1),
   ((0, [], 4, 11), 1),
   ((0, [], 5, 10), 2),
   ((0, [], 5, 11), 2),
   ((0, [], 6, 10), 1),
   ((0, [], 6, 11), 1),
   ((0, [false, false, true, false], 1, 3), 0),
   ((0, [false, false, true, false], 2, 1), 1),
   ((0, [false, false, true, false], 4, 0), 1),
   ((0, [false, false, true, false], 4, 1), 0),
   ((0, [false, false, true, false], 5, 1), 1),
   ((0, [false, false, true, false], 6, 1), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, false, true, false], 1, 0), 0),
   ((0, [false, true, false, false, true, false], 1, 2), 0),
   ((0, [false, true, false, false, true, false], 2, 2), 2),
   ((0, [false, true, false, false, true, false], 4, 2), 1),
   ((0, [false, true, false, false, true, false], 5, 2), 2),
   ((0, [false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, true, false, false, true, false], 2, 3), 1),
   ((0, [false, true, false, true, false, false, true, false], 4, 3), 0),
   ((0, [false, true, false, true, false, false, true, false], 5, 3), 1),
   ((0, [false, true, false, true, false, false, true, false], 6, 3), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 6, 2), 0),
   ((2, [], 0, 10), 1),
   ((2, [], 0, 11), 1),
   ((3, [], 1, 10), 1),
   ((3, [], 1, 11), 1),
   ((3, [], 3, 10), 1),
   ((3, [], 3, 11), 1),
   ((3, [], 5, 10), 1),
   ((3, [], 5, 11), 1),
   ((3, [], 6, 10), 1),
   ((3, [], 6, 11), 1),
   ((3, [], 7, 10), 0),
   ((3, [], 7, 11), 0),
   ((3, [false, false, true, false], 1, 0), 1),
   ((3, [false, false, true, false], 3, 0), 1),
   ((3, [false, false, true, false], 5, 0), 1),
   ((3, [false, false, true, false], 6, 0), 1),
   ((3, [false, false, true, false], 7, 0), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, false, true, false], 1, 2), 1),
   ((3, [false, true, false, false, true, false], 3, 2), 1),
   ((3, [false, true, false, false, true, false], 5, 2), 1),
   ((3, [false, true, false, false, true, false], 6, 2), 1),
   ((3, [false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), -1),
   ((3, [false, true, false, true, false, false, true, false], 1, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 3, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 5, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 6, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 7, 3), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), -2),
   ((3, [false, true, false, true, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 7, 2), -1),
   ((4, [], 0, 10), 0),
   ((4, [], 0, 11), 0),
   ((4, [false, false, true, false], 0, 1), 1),
   ((4, [false, false, true, false, false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), -1),
   ((4, [false, true, false, true, false, false, true, false], 0, 3), -1),
   ((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), -2),
   ((4, [false, true, false, true, false, true, false, false, true, false], 0, 2), 0)]
def tabT : Tab :=
  [((0, [], 1, 10), -2),
   ((0, [], 1, 11), -2),
   ((0, [], 2, 10), -1),
   ((0, [], 2, 11), -1),
   ((0, [], 4, 10), -2),
   ((0, [], 4, 11), -2),
   ((0, [], 5, 10), -2),
   ((0, [], 5, 11), -2),
   ((0, [], 6, 10), -1),
   ((0, [], 6, 11), -1),
   ((0, [false, false, true, false], 1, 3), 0),
   ((0, [false, false, true, false], 2, 1), -1),
   ((0, [false, false, true, false], 4, 0), -1),
   ((0, [false, false, true, false], 4, 1), -2),
   ((0, [false, false, true, false], 5, 1), -2),
   ((0, [false, false, true, false], 6, 1), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, false, true, false], 1, 0), 0),
   ((0, [false, true, false, false, true, false], 1, 2), -1),
   ((0, [false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, true, false, false, true, false], 2, 3), 1),
   ((0, [false, true, false, true, false, false, true, false], 4, 3), 0),
   ((0, [false, true, false, true, false, false, true, false], 5, 3), 0),
   ((0, [false, true, false, true, false, false, true, false], 6, 3), 1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 2, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 4, 2), -1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 5, 2), -1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 6, 2), 0),
   ((2, [], 0, 10), -2),
   ((2, [], 0, 11), -2),
   ((3, [], 1, 10), -1),
   ((3, [], 1, 11), -1),
   ((3, [], 3, 10), -2),
   ((3, [], 3, 11), -2),
   ((3, [], 5, 10), -2),
   ((3, [], 5, 11), -2),
   ((3, [], 6, 10), -2),
   ((3, [], 6, 11), -2),
   ((3, [], 7, 10), -1),
   ((3, [], 7, 11), -1),
   ((3, [false, false, true, false], 1, 0), -1),
   ((3, [false, false, true, false], 3, 0), -2),
   ((3, [false, false, true, false], 5, 0), -2),
   ((3, [false, false, true, false], 6, 0), -2),
   ((3, [false, false, true, false], 7, 0), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 0),
   ((3, [false, true, false, true, false, false, true, false], 1, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 3, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 5, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 6, 3), 0),
   ((3, [false, true, false, true, false, false, true, false], 7, 3), 1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 1, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 3, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 5, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 6, 2), -1),
   ((3, [false, true, false, true, false, true, false, false, true, false], 7, 2), 0),
   ((4, [], 0, 10), 0),
   ((4, [], 0, 11), 0),
   ((4, [false, false, true, false], 0, 1), -1),
   ((4, [false, false, true, false, false, true, false, false, true, false], 0, 2), 1),
   ((4, [false, true, false, false, true, false], 0, 2), 1),
   ((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), 1),
   ((4, [false, true, false, true, false, false, true, false], 0, 3), 2),
   ((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), 2),
   ((4, [false, true, false, true, false, true, false, false, true, false], 0, 2), 1)]

theorem okD : okT tabD dgt sD 0 = true := by decide +kernel
theorem okS : okT tabS siz sS 2 = true := by decide +kernel
theorem okTh : okT tabT (fun g => - thr g) sT 2 = true := by decide +kernel

/-! ## A whole epoch -/

section
variable {tab : Tab} {va : Grp → Int} {st : Aut Int} {k0 : Int}

/-- A frame while the tokens are read and after; `T` are the unread ones, `c` the weight of all. -/
def In (tab : Tab) (va : Grp → Int) (st : Aut Int) (c : Int) (f : XF) (T : List Grp) : Prop :=
  ∃ m k p b fr l h, lk tab (p, b, fr, l) = some h ∧ pad f.y = repw p [false, true] ++ false :: (b ++ rst T m k) ∧
    Sd l T m k ∧ Grow.Good T ∧ gc f.gs = true ∧ far4 f.gs = true ∧ c + h ≤ sm va f.gs + tot st l T ∧
    ((fr = 0 ∧ Fr2 f.gs) ∨ (fr = 1 ∧ ∀ p r, f.gs ≠ (p, 1) :: r) ∨ (2 ≤ fr ∧ ∃ t, f.gs = (fr, 1) :: t))

theorem lk_row (hT : okT tab va st k0 = true) {s : Nat × List Bool × Nat × Nat} {h : Int} (hs : lk tab s = some h) :
    row tab va st k0 (s, h) = true := by
  simp only [okT, Bool.and_eq_true] at hT
  simp only [lk, Option.map_eq_some_iff] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have h1 := List.mem_of_find?_eq_some hr
  have h2 := List.find?_some hr
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact List.all_eq_true.mp hT.1.1.1 r h1

theorem fin_next {c v w : Int} {E : Bool} {a o : List Grp} {y b : List Bool} {p l m k : Nat} {T : List Grp}
    (h : fin tab va v E a p b l w = true) (hy : pad y = repw p [false, true] ++ false :: (b ++ rst T m k)) (hS : Sd l T m k)
    (hG : Grow.Good T) (ho : gc o = true) (h4 : far4 o = true) (hF : E = false → Fr2 o)
    (hc : c + v ≤ sm va o + (w + tot st l T)) : In tab va st c ⟨a ++ o, y⟩ T := by
  simp only [fin, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i h' hl
    simp only [decide_eq_true_eq] at h3
    refine ⟨m, k, p, b, frt a, l, h', hl, hy, hS, hG, gc_append h2 ho, far4_append h2 h4, by simp only [sm_append]; omega, ?_⟩
    cases a with
    | nil =>
      refine Or.inl ⟨rfl, hF ?_⟩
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

/-- **One pass.** -/
theorem in_step (hst : ∀ l t, (st l t).1 < 10) (hT : okT tab va st k0 = true) {c : Int} {f f' : XF} {T : List Grp}
    (hI : In tab va st c f T) (hn : ¬ Ovf f) (hs : spass f = some f') : ∃ T', In tab va st c f' T' := by
  obtain ⟨m, k, p, b, fr, l, h, hl, hy, hS, hG, hg, h4, hc, hfr⟩ := hI
  have hr := lk_row hT hl
  simp only [okT, Bool.and_eq_true] at hT
  simp only [row, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨hC, hE⟩, -⟩ := hr
  have hy' : pad f.y = false :: (repw p [true, false] ++ b ++ rst T m k) := by
    rw [hy, Grow.flip]; simp [List.append_assoc]
  rcases spass_split f f' hs hn with ⟨o, ho, hs⟩ | ⟨-, ⟨h0, -⟩ | ⟨p', r, hp', hgs, hs⟩⟩
  · have hf2 : fr < 2 := by
      rcases hfr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, t, ht⟩
      · omega
      · omega
      · rw [ht] at ho
        have := core_nonpass (g := (fr, 1)) (by simp [isPass]) ho
        simp at this
    have hv := sm_core hT.1.2 hT.2 _ _ hg h4 ho
    obtain ⟨-, -, h4o⟩ := up_core _ _ hg h4 ho
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩ :=
      ck_scan Int.add_assoc st hst _ _ _ _ _ _ _ _ T m k hG hS (hC.resolve_left (by omega))
    simp only [scanC, hy', e, Option.map_some, Option.some.injEq] at hs
    rw [← hs]
    exact ⟨T1, fin_next hk e2 S g (core_gc _ _ hg ho) h4o (fun _ => core_fr2 ho) (by omega)⟩
  · rw [h0] at hg; simp [gc] at hg
  · have hfr' : fr ≠ 1 ∧ p' = if fr = 0 then 2 else fr := by
      rcases hfr with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, t, ht⟩
      · exact ⟨by omega, by rw [ite_eq_left h]; exact h2 _ _ hgs⟩
      · exact absurd hgs (h2 _ _)
      · rw [ht] at hgs
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hgs
        exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact hgs.1.symm⟩
    have hE := hE.resolve_left hfr'.1
    rw [← hfr'.2, show (if fr = 0 then 3 else fr + 1) = p' + 1 by rw [hfr'.2]; split <;> omega] at hE
    rw [hgs] at hg h4 hc
    simp only [sm, show ¬ p' ≤ 1 by omega, ite_false] at hc
    have h4r : far4 r = true := by simp only [far4, List.all_cons, Bool.and_eq_true] at h4; exact h4.2
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩ := ck_scan Int.add_assoc st hst _ _ _ _ _ _ _ _ T m k hG hS hE
    simp only [scanE, hy', e, Option.map_some] at hs
    rw [ite_eq_left (by omega), Option.some.injEq] at hs
    rw [← hs]
    exact ⟨T1, fin_next hk e2 S g (cl_of_p1 hg).2.2 h4r (fun h => by cases h) (by omega)⟩

theorem in_all (hst : ∀ l t, (st l t).1 < 10) (hT : okT tab va st k0 = true) {c : Int} : ∀ (j : Nat) (g f : XF) (T : List Grp),
    In tab va st c g T → sIter j g = some f → (∀ i h, i < j → sIter i g = some h → ¬ Ovf h) → ∃ T', In tab va st c f T' := by
  intro j
  induction j with
  | zero => intro g f T h e _; cases e; exact ⟨T, h⟩
  | succ j ih =>
    intro g f T h e hn
    rw [sIter_snoc] at e
    cases e1 : sIter j g with
    | none => rw [e1] at e; cases e
    | some f1 =>
      rw [e1] at e
      obtain ⟨T1, h1⟩ := ih g f1 T h e1 fun i x hi => hn i x (by omega)
      exact in_step hst hT h1 (hn j f1 (by omega) e1) e

/-- Some token of the old tape is still unread: after some `01`'s and a rest `b`, a token `t` follows. -/
def Unread (f : XF) : Prop :=
  ∃ p b t T m k, t ∈ toks ∧ pad f.y = repw p [false, true] ++ false :: (b ++ rst (t :: T) m k)

/-- **The general law.** From one overflow, with the groups `1.4`, `T` (farthest first) over a used-up tape, up to the next
one and including it: a token is unread, or the groups have the whole weight of `T`, up to `k0`. -/
theorem law (hst : ∀ l t, (st l t).1 < 10) (hT : okT tab va st k0 = true) (T : List Grp) (hG : Grow.Good T) (y : List Bool)
    (hu : usd y = true) (g f : XF) (j : Nat) (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) : Unread f ∨ tot st 0 T - k0 ≤ sm va f.gs := by
  obtain ⟨m, k, h1, h2⟩ := fr_start T hG y hu g hg
  have hs : lk tab (0, [false, true, false, false, true, false], 1, 0) = some 0 := by
    simp only [okT, Bool.and_eq_true, beq_iff_eq] at hT; exact hT.1.1.2
  obtain ⟨T', m', k', p, b, fr, l, h, hl, hy, -, hG', -, -, hc, -⟩ := in_all (c := tot st 0 T) hst hT j g f T
    ⟨m, k + 8, 0, [false, true, false, false, true, false], 1, 0, 0, hs, h2, ⟨by omega, by simp, by simp, fun _ => by omega⟩, hG,
      by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; simp [sm],
      Or.inr (Or.inl ⟨rfl, fun p r h => by rw [h1] at h; simp at h⟩)⟩ hj hn
  cases T' with
  | cons t T' => exact Or.inl ⟨p, b, t, T', m', k', hG' t List.mem_cons_self, hy⟩
  | nil =>
    have hr := lk_row hT hl
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [tot] at hc
    exact Or.inr (by omega)
end

theorem nxt_lt (l : Nat) (t : Grp) : nxt l t < 10 := by unfold nxt; (repeat' split) <;> omega

/-! ## The three laws in plain numbers -/

/-- Sum of `h l t` over the old tape, `l` the class before `t`. -/
def cou (h : Nat → Grp → Int) : Nat → List Grp → Int
  | _, [] => 0
  | l, t :: T => h l t + cou h (nxt l t) T

def digits (gs : List Grp) : Int := sm dgt gs
def size (gs : List Grp) : Int := sm siz gs
/-- The `3.3`'s, with the few groups `p.1`, `p ≥ 3`, that may still give one. -/
def threes (gs : List Grp) : Int := sm thr gs

theorem sm_neg (va : Grp → Int) : ∀ gs, sm (fun g => - va g) gs = - sm va gs
  | [] => rfl
  | g :: t => by simp only [sm, sm_neg va t]; split <;> omega

theorem toks_two {t : Grp} (h : t ∈ toks) : ¬ t.1 ≤ 1 := by
  have := List.all_eq_true.mp (show toks.all (fun t => decide (¬ t.1 ≤ 1)) = true by decide) t h
  simpa using this

theorem tot_D : ∀ (l : Nat) (T : List Grp), Grow.Good T → tot sD l T = digits T + cou gd l T
  | _, [], _ => rfl
  | l, t :: T, h => by
    have := toks_two (h t List.mem_cons_self)
    simp only [tot, tot_D _ T fun x hx => h x (List.mem_cons_of_mem _ hx), digits, sm, cou, this, ite_false]
    simp only [sD]; omega
theorem tot_S : ∀ (l : Nat) (T : List Grp), Grow.Good T → tot sS l T = size T + cou gd l T - cou bd l T - cou pa l T
  | _, [], _ => rfl
  | l, t :: T, h => by
    have := toks_two (h t List.mem_cons_self)
    simp only [tot, tot_S _ T fun x hx => h x (List.mem_cons_of_mem _ hx), size, sm, cou, this, ite_false]
    simp only [sS]; omega
theorem tot_T : ∀ (l : Nat) (T : List Grp), Grow.Good T → tot sT l T = cou bd l T - threes T - cou cr l T
  | _, [], _ => rfl
  | l, t :: T, h => by
    have := toks_two (h t List.mem_cons_self)
    simp only [tot, tot_T _ T fun x hx => h x (List.mem_cons_of_mem _ hx), threes, sm, cou, this, ite_false]
    simp only [sT]; omega

section
variable (T : List Grp) (hG : Grow.Good T) (y : List Bool) (hu : usd y = true) (g f : XF) (j : Nat)
  (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
  (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h)
include hG hu hg hj hn

/-- **Digits are never lost**, and there is one more for every cluster that does not end in `3.3`. -/
theorem digits_grow : Unread f ∨ digits T + cou gd 0 T ≤ digits f.gs := by
  have := law (fun l t => nxt_lt l t) okD T hG y hu g f j hg hj hn
  rw [tot_D 0 T hG] at this
  exact this.imp id fun h => by unfold digits at *; omega

/-- **Size** falls only by a cluster that ends in `3.3` and by an a or d right after a `3.3`. -/
theorem size_grow : Unread f ∨ size T + cou gd 0 T - cou bd 0 T - cou pa 0 T - 2 ≤ size f.gs := by
  have := law (fun l t => nxt_lt l t) okS T hG y hu g f j hg hj hn
  rw [tot_S 0 T hG] at this
  exact this.imp id fun h => by unfold size at *; omega

/-- **New `3.3`'s come only from crowded places**, and one at the end of a cluster is lost. -/
theorem threes_few : Unread f ∨ threes f.gs ≤ threes T - cou bd 0 T + cou cr 0 T + 2 := by
  have := law (fun l t => nxt_lt l t) okTh T hG y hu g f j hg hj hn
  rw [tot_T 0 T hG, sm_neg] at this
  exact this.imp id fun h => by unfold threes at *; omega
end

end U89727.Laws
