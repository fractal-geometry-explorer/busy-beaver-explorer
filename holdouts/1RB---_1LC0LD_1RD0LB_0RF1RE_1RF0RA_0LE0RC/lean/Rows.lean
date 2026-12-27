import Runs

/-! # Only the last row can stop the rules

Row by row, the rules of `Stack.lean` leave two ways to run out of answers, and both are about the last row, the value `e` that a way
back reads at the right end (`Sk.dn lv 0 e []`):

* `Sk.Small`: that value is 0, 2 or 4;
* `Sk.Lone`: the head turns at the marker `b` just before the last row while no other marker `b` is left.

Every other row is at least 5 when it is read and stays so (`rule_good`), and a turn at any other marker `b` puts a new `b` right behind
the next row (`turn_new_b`).  `not_halts_of_last`: the machine never halts if neither happens.  All proofs are by the kernel. -/

namespace H99408

open TM

/-- A level made from an even row of at least 6, or from an odd row of at least 5. -/
def Fit (p : Nat × Mk) : Prop := p.2 = .c → 3 ≤ p.1

/-- Rows of at least 7, and the last one at least 2. -/
def Long : List Nat → Prop
  | [] => True
  | [b] => 2 ≤ b
  | b :: l => 7 ≤ b ∧ Long l

/-- Some level has the marker `b`. -/
def HasB (lv : List (Nat × Mk)) : Prop := ∃ n, (n, Mk.b) ∈ lv

/-- What every state of a run satisfies. -/
def Sk.Good : Sk → Prop
  | .up lv x y l => (∀ p ∈ lv, Fit p) ∧ HasB lv ∧ Long (bump x l) ∧ 1 ≤ y ∧
      (l = [] → 2 ≤ y) ∧ (l ≠ [] → 7 ≤ y + 2 * x ∧ y % 2 = 1)
  | .dn lv k e l => (∀ p ∈ lv, Fit p) ∧ k = 0 ∧ Long l ∧ (l ≠ [] → 5 ≤ e) ∧ (HasB lv ∨ (l ≠ [] ∧ e % 2 = 1))

/-- The way back reads 0, 2 or 4 in the last row. -/
def Sk.Small : Sk → Prop
  | .dn _ _ e [] => e % 2 = 0 ∧ e ≤ 4
  | _ => False

/-- The head turns at the marker `b` before the last row, and there is no other `b`. -/
def Sk.Lone : Sk → Prop
  | .up ((_, .b) :: lv) _ _ [] => ¬ HasB lv
  | _ => False

theorem long_bump {j k : Nat} (h : j ≤ k) : ∀ {l : List Nat}, Long (bump j l) → Long (bump k l) := by
  intro l
  induction l with
  | nil => intro h; exact h
  | cons b l ih =>
    cases l with
    | nil => simp only [bump, Long]; omega
    | cons c l =>
      cases l with
      | nil => simp only [bump, Long]; omega
      | cons d l => simp only [bump, Long]; exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩

theorem long_cons {f : Nat} {l : List Nat} (h2 : 2 ≤ f) (h7 : l ≠ [] → 7 ≤ f) (hl : Long l) : Long (f :: l) := by
  cases l with
  | nil => exact h2
  | cons b l => exact ⟨h7 (by simp), hl⟩

theorem long_head {f : Nat} {l : List Nat} (h : Long (f :: l)) : 2 ≤ f ∧ (l ≠ [] → 7 ≤ f) ∧ Long l := by
  cases l with
  | nil => exact ⟨h, by simp, trivial⟩
  | cons b l => exact ⟨by have := h.1; omega, fun _ => h.1, h.2⟩

theorem bump_nil {k : Nat} {l : List Nat} : bump k l = [] ↔ l = [] := by
  cases l with
  | nil => simp [bump]
  | cons b l => cases l <;> simp [bump]

theorem first_cons {x y : Nat} {l : List Nat} (h : l ≠ []) : first x y l = y + 2 * x := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => rfl

theorem HasB.tail {n : Nat} {m : Mk} {lv : List (Nat × Mk)} (h : HasB ((n, m) :: lv)) (hm : m ≠ .b) : HasB lv := by
  obtain ⟨i, h⟩ := h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact absurd rfl hm
  · exact ⟨i, h⟩

theorem HasB.cons {p : Nat × Mk} {lv : List (Nat × Mk)} (h : HasB lv) : HasB (p :: lv) := by
  obtain ⟨i, h⟩ := h; exact ⟨i, List.mem_cons_of_mem _ h⟩

/-! The five rules with a condition, as equations. -/

theorem rule_b {n x y : Nat} {lv : List (Nat × Mk)} {l : List Nat} (h : 2 ≤ first x y l) :
    rule (.up ((n, .b) :: lv) x y l) = some (.dn ((n, .a) :: lv) 0 (first x y l - 2) (bump x l)) := by
  simp only [rule]; rw [ite_eq_left h]

theorem rule_even {k e f : Nat} {lv : List (Nat × Mk)} {l : List Nat} (h : e % 2 = 0) :
    rule (.dn lv k e (f :: l)) = some (.dn ((k + e / 2, .c) :: lv) 0 (f - 1) l) := by
  simp only [rule]; rw [ite_eq_left h]

theorem rule_odd {k e f : Nat} {lv : List (Nat × Mk)} {l : List Nat} (h : ¬ e % 2 = 0) (h2 : 2 ≤ k + e / 2 ∧ 2 ≤ f) :
    rule (.dn lv k e (f :: l)) = some (.dn ((k + e / 2 - 2, .b) :: lv) 0 (f - 2) l) := by
  simp only [rule]; rw [ite_eq_right h, ite_eq_left h2]

theorem rule_end_odd {k e : Nat} {lv : List (Nat × Mk)} (h : e % 2 = 1) :
    rule (.dn lv k e []) = some (.up lv (k + e / 2 + 1) 2 []) := by
  simp only [rule]; rw [ite_eq_left h]

theorem rule_end_even {k e : Nat} {lv : List (Nat × Mk)} (h : ¬ e % 2 = 1) (h2 : 1 ≤ k + e / 2) :
    rule (.dn lv k e []) = some (.up lv (k + e / 2 - 1) 3 [1]) := by
  simp only [rule]; rw [ite_eq_right h, ite_eq_left h2]

/-- **The rules always have an answer**, and it is good again, unless the last row is small or the last `b` is used up there. -/
theorem rule_good {s : Sk} (h : s.Good) (h1 : ¬ s.Small) (h2 : ¬ s.Lone) : ∃ s', rule s = some s' ∧ s'.Good := by
  cases s with
  | up lv x y l =>
    obtain ⟨hf, hb, hl, hy, h0, hc⟩ := h
    cases lv with
    | nil => obtain ⟨n, h⟩ := hb; cases h
    | cons p lv =>
      obtain ⟨n, m⟩ := p
      have hf' : ∀ p ∈ lv, Fit p := fun p hp => hf p (List.mem_cons_of_mem _ hp)
      have hy2 := le_first x y l
      have hy3 := le_first (x + 1) y l
      cases m with
      | a =>
        refine ⟨_, rfl, ?_⟩
        refine ⟨hf', hb.tail (by simp), ?_, by omega, by simp, fun _ => ⟨by omega, by omega⟩⟩
        have h := long_cons (f := first (x + 1) y l - 1) (l := bump (x + 1) l) (by omega)
          (fun h => by have := hc (mt bump_nil.mpr h); omega) (long_bump (Nat.le_succ x) hl)
        exact long_bump (Nat.zero_le n) (by rw [bump_zero]; exact h)
      | c =>
        have hn : 3 ≤ n := hf (n, .c) (by simp) rfl
        refine ⟨_, rfl, ?_⟩
        refine ⟨hf', hb.tail (by simp), ?_, by omega, by simp, fun _ => ⟨by omega, by omega⟩⟩
        have h := long_cons (f := first x y l) (l := bump x l)
          (by by_cases h : l = []
              · have := h0 h; omega
              · have := hc h; omega)
          (fun h => by have := hc (mt bump_nil.mpr h); omega) hl
        exact long_bump (Nat.zero_le n) (by rw [bump_zero]; exact h)
      | b =>
        have h2f : 2 ≤ first x y l := by
          by_cases h : l = []
          · have := h0 h; omega
          · have := hc h; omega
        refine ⟨_, rule_b h2f, ?_⟩
        refine ⟨?_, rfl, hl, fun h => by have := hc (mt bump_nil.mpr h); omega, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · intro h; cases h
          · exact hf' p hp
        · by_cases h : l = []
          · subst h
            exact .inl (HasB.cons (Classical.byContradiction h2))
          · have := hc h
            exact .inr ⟨mt bump_nil.mp h, by rw [first_cons h]; omega⟩
  | dn lv k e l =>
    obtain ⟨hf, rfl, hl, he, hb⟩ := h
    cases l with
    | nil =>
      have hb : HasB lv := hb.elim id (fun h => absurd rfl h.1)
      by_cases h : e % 2 = 1
      · refine ⟨_, rule_end_odd h, ?_⟩
        exact ⟨hf, hb, trivial, by omega, by simp, by simp⟩
      · have h6 : 6 ≤ e := by
          have : ¬ (e % 2 = 0 ∧ e ≤ 4) := h1
          omega
        refine ⟨_, rule_end_even h (by omega), ?_⟩
        exact ⟨hf, hb, by simp only [bump, Long]; omega, by omega, by simp, fun _ => ⟨by omega, by omega⟩⟩
    | cons f l =>
      have he := he (by simp)
      obtain ⟨hf2, hf7, hl⟩ := long_head hl
      by_cases h : e % 2 = 0
      · refine ⟨_, rule_even h, ?_⟩
        refine ⟨?_, rfl, hl, fun h => by have := hf7 h; omega, .inl ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · intro _; show 3 ≤ 0 + e / 2; omega
          · exact hf p hp
        · exact (hb.elim id (fun h => by omega)).cons
      · refine ⟨_, rule_odd h ⟨by omega, hf2⟩, ?_⟩
        refine ⟨?_, rfl, hl, fun h => by have := hf7 h; omega, .inl ⟨_, List.mem_cons_self⟩⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · intro h; cases h
        · exact hf p hp

/-- **A turn before any other row makes a new `b`** right behind that row: the lowest `b` moves by one row at a time. -/
theorem turn_new_b {lv : List (Nat × Mk)} {n x y f : Nat} {l : List Nat} (h : (Sk.up ((n, .b) :: lv) x y (f :: l)).Good) :
    ∃ k e l', rules 2 (.up ((n, .b) :: lv) x y (f :: l)) = some (.dn ((k, .b) :: (n, .a) :: lv) 0 e l') := by
  obtain ⟨_, _, hl, _, _, hc⟩ := h
  have hc := hc (by simp)
  obtain ⟨g, l', hg⟩ : ∃ g l', bump x (f :: l) = g :: l' := by
    cases h : bump x (f :: l) with
    | nil => exact absurd (bump_nil.mp h) (by simp)
    | cons g l' => exact ⟨g, l', rfl⟩
  rw [hg] at hl
  have hg2 := (long_head hl).1
  have e1 := rule_b (n := n) (lv := lv) (x := x) (y := y) (l := f :: l) (by simp only [first]; omega)
  simp only [first, hg] at e1
  have e2 := rule_odd (k := 0) (e := y + 2 * x - 2) (f := g) (lv := (n, .a) :: lv) (l := l') (by omega) ⟨by omega, hg2⟩
  exact ⟨_, _, l', by simp only [rules, e1, e2, Option.bind_some]; rfl⟩

theorem rules_good {s : Sk} (h : s.Good) (hs : ∀ n s', rules n s = some s' → ¬ s'.Small ∧ ¬ s'.Lone) :
    ∀ n, rules n s ≠ none := by
  intro n
  induction n generalizing s with
  | zero => intro h; cases h
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hs 0 s rfl
    obtain ⟨s', e, h'⟩ := rule_good h h1 h2
    have := ih h' (fun m t ht => hs (m + 1) t (by simp only [rules, e, Option.bind_some]; exact ht))
    simpa only [rules, e, Option.bind_some] using this

theorem good_first1 : first1.Good := by
  refine ⟨?_, ⟨9, by decide⟩, by simp only [bump, Long]; omega, by decide, by decide, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [Fit]

theorem good_first2 : first2.Good := by
  refine ⟨?_, ⟨1, by decide⟩, by simp only [bump, Long]; omega, by decide, by decide, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp [Fit]

/-- **Only the last row matters**: 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC never halts from blank tape, unless a way back reads 0, 2 or 4
in the last row, or the head turns before the last row at the only `b` left. -/
theorem not_halts_of_last (h : ∀ n s, rules n first1 = some s → ¬ s.Small ∧ ¬ s.Lone) : ¬ HaltsFromBlank :=
  not_halts_blank_rules (rules_good good_first1 h)

/-- The same for 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB. -/
theorem not_halts_sister_of_last (h : ∀ n s, rules n first2 = some s → ¬ s.Small ∧ ¬ s.Lone) : ¬ TM.Halts sis (blankCfg .A) :=
  not_halts_sister_rules (rules_good good_first2 h)

end H99408
