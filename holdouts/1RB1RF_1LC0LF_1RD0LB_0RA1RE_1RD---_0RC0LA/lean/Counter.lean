import Pass

/-! # Between overflows the counter never stops

Call a list of groups *good* if every group has `q ≥ 1` and `p ≥ 1`, and every group but the leftmost (the last
in the list, which is nearest first) has `p ≥ 2`. On a good tape the pass of `Pass.lean` is always defined, except
when the carry reaches a leftmost group `1.q` with `q mod 3 = 1` (an *overflow*), and its result is good again
(`pass_total`). With `pass_sound` this gives `no_halt_until_overflow`: from a good frame the machine runs pass
after pass without halting for as long as no overflow comes.
-/

namespace H89727

open TM

def Strong (g : Grp) : Prop := 2 ≤ g.1 ∧ 1 ≤ g.2
def Weak (g : Grp) : Prop := 1 ≤ g.1 ∧ 1 ≤ g.2

/-- Every group strong, except possibly the last (leftmost) one, which is weak. -/
def Good (l : List Grp) : Prop :=
  ∃ a b, l = a ++ b ∧ (∀ g ∈ a, Strong g) ∧ (b = [] ∨ ∃ g, b = [g] ∧ Weak g)

theorem good_nil : Good [] := ⟨[], [], rfl, by simp, Or.inl rfl⟩

theorem good_single (g : Grp) (h : Weak g) : Good [g] := ⟨[], [g], rfl, by simp, Or.inr ⟨g, rfl, h⟩⟩

theorem good_append (a l : List Grp) (ha : ∀ g ∈ a, Strong g) (hl : Good l) : Good (a ++ l) := by
  obtain ⟨a', b, rfl, ha', hb⟩ := hl
  refine ⟨a ++ a', b, by simp, ?_, hb⟩
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact ha g h
  · exact ha' g h

theorem good_cons (g : Grp) (l : List Grp) (hg : Strong g) (hl : Good l) : Good (g :: l) :=
  good_append [g] l (by simp [hg]) hl

theorem good_suffix (a l : List Grp) (h : Good (a ++ l)) : Good l := by
  obtain ⟨a', b, hab, ha', hb⟩ := h
  -- l is a suffix of a' ++ b
  rcases List.append_eq_append_iff.1 hab with ⟨c, rfl, hc⟩ | ⟨c, hc, rfl⟩
  · -- a' = a ++ c, l = c ++ b
    exact ⟨c, b, hc, fun g hg => ha' g (by simp [hg]), hb⟩
  · -- a = a' ++ c, b = c ++ l
    rcases hb with hb0 | ⟨g, hgb, hw⟩
    · have : l = [] := (List.append_eq_nil_iff.mp hb0).2
      subst this; exact good_nil
    · rcases List.append_eq_singleton_iff.1 hgb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact good_single g hw
      · exact good_nil

/-- The head of a good list is strong unless it is the only group. -/
theorem good_head (g : Grp) (r : List Grp) (h : Good (g :: r)) : Weak g ∧ (r ≠ [] → Strong g) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  cases a with
  | nil =>
    simp at hab
    rcases hb with rfl | ⟨g', rfl, hw⟩
    · simp at hab
    · simp at hab; obtain ⟨rfl, rfl⟩ := hab; exact ⟨hw, fun h => absurd rfl h⟩
  | cons x a =>
    simp at hab; obtain ⟨rfl, rfl⟩ := hab
    have := ha g (by simp)
    exact ⟨⟨by have := this.1; omega, this.2⟩, fun _ => this⟩

theorem strong_of_isPass (g : Grp) (h : isPass g = true) : 1 ≤ g.1 ∧ 2 ≤ g.2 := by
  obtain ⟨p, q⟩ := g; rw [isPass_iff] at h; exact ⟨h.1, h.2.1⟩

theorem Rs_strong (g : Grp) (hg : isPass g = true) : ∀ x ∈ Rs g, Strong x := by
  obtain ⟨p, q⟩ := g
  have := strong_of_isPass _ hg
  intro x hx
  simp only [Rs] at hx
  split at hx <;> simp [List.mem_replicate] at hx <;> rcases hx with ⟨-, rfl⟩ | rfl <;> simp [Strong] <;> omega

theorem flatMap_Rs_strong (pre : List Grp) (h : ∀ g ∈ pre, isPass g = true) : ∀ x ∈ pre.flatMap Rs, Strong x := by
  intro x hx
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
  exact Rs_strong g (h g hg) x hx

/-- The merged group of an E-turn with turning value `P` is weak, and strong if `P ≥ 2`. -/
theorem MRs_good (g : Grp) (hg : isPass g = true) (P : Nat) (hP : 1 ≤ P) (r : List Grp) (hr : Good r)
    (hPr : r ≠ [] → 2 ≤ P) : Good (MRs g P ++ r) := by
  obtain ⟨p, q⟩ := g
  have := strong_of_isPass _ hg
  simp only [MRs]
  split
  · rw [List.append_assoc]
    refine good_append _ _ (by simp [Strong]) ?_
    rcases r with _ | ⟨y, r⟩
    · exact good_single _ ⟨hP, by simp⟩
    · exact good_cons _ _ ⟨hPr (by simp), by simp⟩ hr
  · rw [List.append_assoc]
    refine good_append _ _ (by simp [Strong]) ?_
    rcases r with _ | ⟨y, r⟩
    · exact good_single _ ⟨hP, by simp⟩
    · exact good_cons _ _ ⟨hPr (by simp), by simp⟩ hr

theorem newEnd_good (e : Nat) (he : 1 ≤ e) (l : List Grp) (hl : Good l) :
    1 ≤ (newEnd e l).1 ∧ Good (newEnd e l).2 := by
  simp only [newEnd]
  split
  · exact ⟨by omega, hl⟩
  · exact ⟨Nat.le_refl 1, good_cons _ _ ⟨Nat.le_refl 2, by omega⟩ hl⟩

theorem dw_head (p : Grp → Bool) : ∀ (l : List Grp) (g : Grp) (r : List Grp), l.dropWhile p = g :: r → p g = false
  | [], g, r, h => by simp at h
  | x :: l, g, r, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact dw_head p l g r h
    · rename_i hx
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using hx

/-- The carry reaches a leftmost group `1.q`, `q mod 3 = 1`: the pass is not defined. -/
def OverflowAt (gs : List Grp) : Prop := ∃ q, gs.dropWhile isPass = [(1, q)] ∧ q % 3 = 1

theorem pass_total (e : Nat) (he : 1 ≤ e) (gs : List Grp) (hg : Good gs) (hno : ¬ OverflowAt gs) :
    ∃ f', pass ⟨e, gs⟩ = some f' ∧ 1 ≤ f'.e ∧ Good f'.gs := by
  have hsplit : gs = gs.takeWhile isPass ++ gs.dropWhile isPass := (List.takeWhile_append_dropWhile).symm
  have hpre : ∀ g ∈ gs.takeWhile isPass, isPass g = true := fun g hg => mem_takeWhile hg
  have hrest : Good (gs.dropWhile isPass) := good_suffix _ _ (hsplit ▸ hg)
  have hhead : ∀ g r, gs.dropWhile isPass = g :: r → isPass g = false := dw_head isPass gs
  simp only [pass, show e ≠ 0 by omega, if_false]
  unfold OverflowAt at hno
  generalize gs.takeWhile isPass = pre at *
  generalize gs.dropWhile isPass = rest at *
  rcases rest with _ | ⟨⟨p, q⟩, r⟩
  · -- the carry reaches the blank: a bounce
    simp only [turn]
    rcases hs : splitLast pre with _ | ⟨a, g⟩
    · exact ⟨_, rfl, Nat.le_refl 1, good_single _ ⟨Nat.le_refl 1, by simp [mEnd]; split <;> omega⟩⟩
    · have hpa := splitLast_eq pre a g hs
      subst hpa
      have hgp : isPass g = true := hpre g (by simp)
      have ha : ∀ x ∈ a, isPass x = true := fun x hx => hpre x (by simp [hx])
      refine ⟨_, rfl, ?_⟩
      have hl : Good (a.flatMap Rs ++ MRs g 1 ++ []) := by
        rw [List.append_assoc]
        exact good_append _ _ (flatMap_Rs_strong a ha) (MRs_good g hgp 1 (Nat.le_refl 1) [] good_nil (by simp))
      exact newEnd_good e he _ hl
  · have hnp := hhead (p, q) r rfl
    obtain ⟨hw, hs⟩ := good_head _ _ hrest
    have hr : Good r := good_suffix [(p, q)] r hrest
    simp only [Weak] at hw
    have hnp' : ¬ (1 ≤ p ∧ 2 ≤ q ∧ q % 3 ≠ 1) := by
      intro h; rw [← isPass_iff] at h; simp [h] at hnp
    have hq : q % 3 = 1 := by omega
    by_cases hp : 2 ≤ p
    · by_cases hq1 : q = 1
      · -- E-turn
        subst hq1
        have ht : turn ((p, 1) :: r) = some (.inr (p + 1, r)) := by simp [turn, hp]
        rw [ht]
        rcases hsl : splitLast pre with _ | ⟨a, g⟩
        · refine ⟨_, rfl, Nat.le_refl 1, ?_⟩
          rcases r with _ | ⟨y, r'⟩
          · exact good_single _ ⟨by omega, by simp [mEnd]; split <;> omega⟩
          · exact good_cons _ _ ⟨by omega, by simp [mEnd]; split <;> omega⟩ hr
        · have hpa := splitLast_eq pre a g hsl
          subst hpa
          have hgp : isPass g = true := hpre g (by simp)
          have ha : ∀ x ∈ a, isPass x = true := fun x hx => hpre x (by simp [hx])
          refine ⟨_, rfl, ?_⟩
          have hl : Good (a.flatMap Rs ++ MRs g (p + 1) ++ r) := by
            rw [List.append_assoc]
            exact good_append _ _ (flatMap_Rs_strong a ha)
              (MRs_good g hgp (p + 1) (by omega) r hr (fun _ => by omega))
          exact newEnd_good e he _ hl
      · -- C-turn
        have hq4 : 4 ≤ q := by omega
        have ht : turn ((p, q) :: r) =
            some (.inl (List.replicate ((q - 4) / 3) (2, 1) ++ [(p + 1, 3)] ++ r)) := by
          simp [turn, hp, hq4, hq]; omega
        rw [ht]
        refine ⟨_, rfl, ?_⟩
        have hl : Good (pre.flatMap Rs ++ (List.replicate ((q - 4) / 3) (2, 1) ++ [(p + 1, 3)] ++ r)) := by
          refine good_append _ _ (flatMap_Rs_strong pre hpre) ?_
          rw [List.append_assoc]
          refine good_append _ _ (by intro x hx; simp [List.mem_replicate] at hx; obtain ⟨-, rfl⟩ := hx; simp [Strong]) ?_
          exact good_cons _ _ ⟨by omega, by omega⟩ hr
        exact newEnd_good e he _ hl
    · -- p = 1: only the leftmost group may have p = 1, and then it is an overflow
      have hr0 : r = [] := by
        cases r with
        | nil => rfl
        | cons y r' => have := (hs (by simp)).1; simp at this; omega
      subst hr0
      exact absurd ⟨q, by rw [show p = 1 by omega], hq⟩ hno

/-- From a good frame, `j` passes in a row without overflow. -/
def passIter : Nat → Frame → Option Frame
  | 0, f => some f
  | j + 1, f => (pass f).bind (passIter j)

theorem passIter_sound (j : Nat) (f f' : Frame) (h : passIter j f = some f') :
    ∃ n, steps n f.cfg = some f'.cfg := by
  induction j generalizing f with
  | zero => simp only [passIter, Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  | succ j ih =>
    simp only [passIter] at h
    cases hp : pass f with
    | none => simp [hp] at h
    | some f1 =>
      simp only [hp, Option.bind_some] at h
      obtain ⟨n1, -, h1⟩ := pass_sound f f1 hp
      obtain ⟨n2, h2⟩ := ih f1 h
      exact ⟨n1 + n2, steps_seq trans h1 h2⟩

/-- Starting from a good frame, either the run reaches a frame at an overflow after some passes, or every
number of passes is defined (and then the machine never halts, since each pass takes at least one step). -/
theorem no_halt_until_overflow (f : Frame) (he : 1 ≤ f.e) (hg : Good f.gs) (j : Nat) :
    (∃ f', passIter j f = some f' ∧ 1 ≤ f'.e ∧ Good f'.gs) ∨
    (∃ i < j, ∃ f', passIter i f = some f' ∧ 1 ≤ f'.e ∧ Good f'.gs ∧ OverflowAt f'.gs) := by
  induction j generalizing f with
  | zero => exact Or.inl ⟨f, rfl, he, hg⟩
  | succ j ih =>
    by_cases ho : OverflowAt f.gs
    · exact Or.inr ⟨0, by omega, f, rfl, he, hg, ho⟩
    · obtain ⟨e, gs⟩ := f
      obtain ⟨f1, hp, he1, hg1⟩ := pass_total e he gs hg ho
      rcases ih f1 he1 hg1 with ⟨f', h', he', hg'⟩ | ⟨i, hi, f', h', he', hg', ho'⟩
      · exact Or.inl ⟨f', by simp [passIter, hp, h'], he', hg'⟩
      · exact Or.inr ⟨i + 1, by omega, f', by simp [passIter, hp, h'], he', hg', ho'⟩

end H89727
