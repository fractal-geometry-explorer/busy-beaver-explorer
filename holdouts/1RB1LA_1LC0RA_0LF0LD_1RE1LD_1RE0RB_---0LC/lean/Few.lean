import Halving
import TM.History
import TM.MapOrbit

/-! # Few starts of the halving map lead to a halt

The frames `hv L a m R` of `Halving.lean` with a regular right side are the states `St` here: `l` are the blocks on the left (each at least 2), `a` is the
block next to the one of `m` ones that is halved, and `ys` are the blocks already made on the right.  A turn halves one block (`m / 2` rounds) and goes on to the next one, through the
right sweep if `m` is even (`turn_iter`).  One number of the start is varied, `m` or one entry of `l`, and all others are fixed.

**The order.** Take two states with lists of the same lengths, where every number of the first is at most the number of the second, and not all of `l`, `a`, `m`
are equal (`Ord`).  If both make the same kind of turn (`kind`, three kinds), the same holds after the turn (`ord_step`).

**The ends.** `turn` ends only at the left end: at `l = []`, `a = 0`, `m = 1`, where the machine halts, and in one other case, `l = []` and `a + m / 2 = 1` with `m` odd, where a
block of length 0 appears and the state is no longer regular.  Both fix all numbers that count, so two starts with the same history cannot both end.

**`few`**, **`few_left`**: of all values of the varied number, fewer than `4^(R + 1)` end within `R + 1` turns.  **`runs`**: from every other start the machine runs on for at
least `R` steps, so it does not halt within `R - 1` steps.  The run from blank tape comes to such a start, `l = [244, 247, 5]`, `a = 187`, `m = 81`
(`real_start`).
-/

set_option autoImplicit false

namespace H40644.Few

open TM TM.History Halving

/-! ## Turns -/

structure St where
  l : List Nat
  a : Nat
  m : Nat
  ys : List Nat

/-- The right sweep over the blocks `y :: ys`: each gains 1 and goes to the left list, and the last one is halved next. -/
def swp (A : List Nat) (y : Nat) : List Nat → St
  | [] => ⟨tl A, hd A, y - 1, []⟩
  | z :: ys => swp ((y + 1) :: A) z ys

/-- One block halved.  `none` is an end. -/
def turn (s : St) : Option St :=
  if s.m % 2 = 1 then
    if s.a + s.m / 2 ≤ 1 then none else some ⟨tl s.l, hd s.l, s.a + s.m / 2 - 1, (s.m / 2 + 1) :: s.ys⟩
  else match s.ys with
    | [] => if s.m = 0 then some ⟨tl s.l, hd s.l, s.a + 2, []⟩ else some ⟨s.l, s.a + s.m / 2 + 4, s.m / 2 - 1, []⟩
    | y :: ys => if s.m = 0 then none else some (swp ((s.m / 2 + 1) :: (s.a + s.m / 2 + 4) :: s.l) y ys)

/-- Every entry is at least `c`. -/
def Min (c : Nat) (l : List Nat) : Prop := ∀ x, x ∈ l → c ≤ x

theorem min_cons {c x : Nat} {l : List Nat} : Min c (x :: l) ↔ c ≤ x ∧ Min c l := by
  simp [Min]

/-- Regular states. -/
def Good (s : St) : Prop := Min 2 s.l ∧ (2 ≤ s.a ∨ s.l = []) ∧ Min 1 s.ys ∧ (1 ≤ s.m ∨ s.ys = [])

theorem min_tl {c : Nat} {l : List Nat} (h : Min c l) : Min c (tl l) := by
  cases l with
  | nil => exact h
  | cons a l => exact (min_cons.mp h).2

theorem hd_good {l : List Nat} (h : Min 2 l) : 2 ≤ hd l ∨ tl l = [] := by
  cases l with
  | nil => exact .inr rfl
  | cons a l => exact .inl (min_cons.mp h).1

theorem swp_good : ∀ (ys A : List Nat) (y : Nat), Min 2 A → 1 ≤ y → Min 1 ys → Good (swp A y ys)
  | [], A, _, h, _, _ => ⟨min_tl h, hd_good h, by simp [Min, swp], .inr rfl⟩
  | _ :: ys, _, _, h, h', k => swp_good ys _ _ (min_cons.mpr ⟨by omega, h⟩) (min_cons.mp k).1 (min_cons.mp k).2

theorem good_turn {s t : St} (g : Good s) (h : turn s = some t) : Good t := by
  obtain ⟨l, a, m, ys⟩ := s
  obtain ⟨g₁, g₂, g₃, g₄⟩ := g
  simp only at g₁ g₂ g₃ g₄
  unfold turn at h
  simp only at h
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨min_tl g₁, hd_good g₁, min_cons.mpr ⟨by omega, g₃⟩, .inl (show 1 ≤ a + m / 2 - 1 by omega)⟩
  · split at h
    · split at h
      · cases h; exact ⟨min_tl g₁, hd_good g₁, g₃, .inr rfl⟩
      · cases h; exact ⟨g₁, .inl (show 2 ≤ a + m / 2 + 4 by omega), g₃, .inr rfl⟩
    · split at h
      · cases h
      · cases h
        exact swp_good _ _ _ (min_cons.mpr ⟨by omega, min_cons.mpr ⟨by omega, g₁⟩⟩) (min_cons.mp g₃).1 (min_cons.mp g₃).2

/-! ## The order -/

/-- The same length, and entry by entry at most. -/
def Le : List Nat → List Nat → Prop
  | [], [] => True
  | x :: l, y :: l' => x ≤ y ∧ Le l l'
  | _, _ => False

/-- Some entry is smaller. -/
def Lt : List Nat → List Nat → Prop
  | x :: l, y :: l' => x < y ∨ Lt l l'
  | _, _ => False

theorem le_refl : ∀ A : List Nat, Le A A
  | [] => trivial
  | _ :: A => ⟨Nat.le_refl _, le_refl A⟩

theorem lt_irrefl : ∀ A : List Nat, ¬ Lt A A
  | [], h => h
  | _ :: A, h => h.elim (Nat.lt_irrefl _) (lt_irrefl A)

theorem le_mid {x z : Nat} (h : x ≤ z) (B : List Nat) : ∀ A : List Nat, Le (A ++ x :: B) (A ++ z :: B)
  | [] => ⟨h, le_refl B⟩
  | _ :: A => ⟨Nat.le_refl _, le_mid h B A⟩

theorem lt_mid {x z : Nat} (h : x < z) (B : List Nat) : ∀ A : List Nat, Lt (A ++ x :: B) (A ++ z :: B)
  | [] => .inl h
  | _ :: A => .inr (lt_mid h B A)

theorem le_tl : ∀ {A A' : List Nat}, Le A A' → Le (tl A) (tl A')
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨_, h⟩ => h

theorem le_hd : ∀ {A A' : List Nat}, Le A A' → hd A ≤ hd A'
  | [], [], _ => Nat.le_refl _
  | _ :: _, _ :: _, ⟨h, _⟩ => h

theorem lt_split : ∀ {A A' : List Nat}, Lt A A' → hd A < hd A' ∨ Lt (tl A) (tl A')
  | _ :: _, _ :: _, h => h

/-- `s` is entry by entry at most `t`, and smaller in `l`, `a` or `m`. -/
def Low (s t : St) : Prop := Le s.l t.l ∧ s.a ≤ t.a ∧ s.m ≤ t.m ∧ Le s.ys t.ys ∧ (Lt s.l t.l ∨ s.a < t.a ∨ s.m < t.m)

def Ord (s t : St) : Prop := Good s ∧ Low s t

theorem ord_irr {s : St} : ¬ Ord s s := by
  rintro ⟨-, -, -, -, -, h | h | h⟩
  · exact lt_irrefl _ h
  · omega
  · omega

theorem low_swp : ∀ {ys ys' A A' : List Nat} {y y' : Nat}, Le A A' → Lt A A' → y ≤ y' → Le ys ys' → Low (swp A y ys) (swp A' y' ys')
  | [], [], _, _, y, y', h, u, k, _ =>
    ⟨le_tl h, le_hd h, show y - 1 ≤ y' - 1 by omega, trivial, (lt_split u).elim (fun u => .inr (.inl u)) .inl⟩
  | _ :: _, _ :: _, A, A', y, y', h, u, k, ⟨k', k''⟩ =>
    low_swp (A := (y + 1) :: A) (A' := (y' + 1) :: A') ⟨by omega, h⟩ (.inr u) k' k''

/-- The kind of a turn: `m` odd; `m = 0`; `m` even and at least 2.  The end that is not a halt counts to the second kind. -/
def kind (s : St) : Nat :=
  if s.m % 2 = 1 then (if s.a + s.m / 2 = 1 then 1 else 0) else if s.m = 0 then 1 else 2

theorem kind_lt (s : St) : kind s < 3 := by
  unfold kind
  repeat' split
  all_goals omega

/-- **One turn keeps two states in order, and not both end.** -/
theorem ord_step {s t : St} (o : Ord s t) (hk : kind s = kind t) :
    (turn s = none → turn t = none → False) ∧ ∀ s' t', turn s = some s' → turn t = some t' → Ord s' t' := by
  obtain ⟨g, o⟩ := o
  suffices h : (turn s = none → turn t = none → False) ∧ ∀ s' t', turn s = some s' → turn t = some t' → Low s' t' from
    ⟨h.1, fun s' t' e e' => ⟨good_turn g e, h.2 s' t' e e'⟩⟩
  obtain ⟨l, a, m, ys⟩ := s
  obtain ⟨l', a', m', ys'⟩ := t
  obtain ⟨-, g₂, -, g₄⟩ := g
  obtain ⟨hl, ha, hm, hy, u⟩ := o
  simp only at g₂ g₄ hl ha hm hy u
  simp only [kind] at hk
  have u' : a < 2 → a < a' ∨ m < m' := fun h => by
    rcases u with u | u
    · rcases g₂ with g | g
      · omega
      · subst g; exact u.elim
    · exact u
  simp only [turn]
  by_cases e : m % 2 = 1
  · rw [ite_eq_left e] at hk
    rw [ite_eq_left e]
    by_cases e' : m' % 2 = 1
    · rw [ite_eq_left e'] at hk
      rw [ite_eq_left e']
      by_cases z : a + m / 2 ≤ 1
      · rw [ite_eq_left z]
        refine ⟨fun _ h => ?_, fun _ _ h => (by cases h)⟩
        by_cases z' : a' + m' / 2 ≤ 1
        · have := u' (by omega)
          split at hk <;> split at hk <;> omega
        · rw [ite_eq_right z'] at h; cases h
      · rw [ite_eq_right z, ite_eq_right (by omega)]
        refine ⟨fun h => (by cases h), fun s' t' h h' => ?_⟩
        cases h; cases h'
        refine ⟨le_tl hl, le_hd hl, show a + m / 2 - 1 ≤ a' + m' / 2 - 1 by omega, ⟨by omega, hy⟩, ?_⟩
        rcases u with u | u
        · rcases lt_split u with u | u
          · exact .inr (.inl u)
          · exact .inl u
        · exact .inr (.inr (show a + m / 2 - 1 < a' + m' / 2 - 1 by omega))
    · rw [ite_eq_right e'] at hk
      have : m' = 0 := by split at hk <;> split at hk <;> omega
      omega
  · rw [ite_eq_right e] at hk
    rw [ite_eq_right e]
    by_cases e' : m' % 2 = 1
    · rw [ite_eq_left e'] at hk
      rw [ite_eq_left e']
      have z : m = 0 ∧ a' + m' / 2 = 1 := by split at hk <;> split at hk <;> omega
      rw [ite_eq_left (show a' + m' / 2 ≤ 1 by omega)]
      obtain rfl : ys = [] := g₄.resolve_left (by omega)
      refine ⟨fun h => ?_, fun _ _ _ h => (by cases h)⟩
      rw [ite_eq_left z.1] at h; cases h
    · rw [ite_eq_right e'] at hk
      rw [ite_eq_right e']
      have z : m = 0 ↔ m' = 0 := by split at hk <;> split at hk <;> omega
      match ys, ys', hy with
      | [], [], _ =>
        by_cases c : m = 0
        · simp only [c, z.mp c, ite_true]
          refine ⟨fun h => (by cases h), fun s' t' h h' => ?_⟩
          cases h; cases h'
          refine ⟨le_tl hl, le_hd hl, show a + 2 ≤ a' + 2 by omega, trivial, ?_⟩
          rcases u with u | u
          · rcases lt_split u with u | u
            · exact .inr (.inl u)
            · exact .inl u
          · exact .inr (.inr (show a + 2 < a' + 2 by omega))
        · simp only [c, mt z.mpr c, ite_false]
          refine ⟨fun h => (by cases h), fun s' t' h h' => ?_⟩
          cases h; cases h'
          refine ⟨hl, show a + m / 2 + 4 ≤ a' + m' / 2 + 4 by omega, show m / 2 - 1 ≤ m' / 2 - 1 by omega, trivial, ?_⟩
          rcases u with u | u
          · exact .inl u
          · exact .inr (.inl (show a + m / 2 + 4 < a' + m' / 2 + 4 by omega))
      | y :: ys, y' :: ys', ⟨h₁, h₂⟩ =>
        have c : m ≠ 0 := by
          rcases g₄ with g | g
          · omega
          · cases g
        simp only [c, mt z.mpr c, ite_false]
        refine ⟨fun h => (by cases h), fun s' t' h h' => ?_⟩
        cases h; cases h'
        refine low_swp ⟨by omega, by omega, hl⟩ (.inr ?_) h₁ h₂
        rcases u with u | u
        · exact .inr u
        · exact .inl (by omega)

/-! ## Few starts -/

/-- A family in order, one start for every `x`. -/
theorem few_of (F : Nat → St) (hF : ∀ x z, x < z → Ord (F x) (F z)) (R : Nat) :
    ∃ L : List Nat, L.length < 4 ^ (R + 1) ∧ ∀ x, Ends turn R (F x) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun s => ∃ x, s = F x) (by
    rintro s t ⟨x, rfl⟩ ⟨z, rfl⟩
    rcases Nat.lt_trichotomy x z with h | rfl | h
    · exact .inr (.inl (hF _ _ h))
    · exact .inl rfl
    · exact .inr (.inr (hF _ _ h)))
  classical
  refine ⟨L.map fun s => if h : ∃ x, s = F x then h.choose else 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun x h => ?_⟩
  refine List.mem_map.2 ⟨F x, b _ ⟨⟨x, rfl⟩, h⟩, ?_⟩
  have w : ∃ z, F x = F z := ⟨x, rfl⟩
  rw [dite_eq_left w]
  have e := w.choose_spec
  rcases Nat.lt_trichotomy w.choose x with h | h | h
  · have o := hF _ _ h; rw [← e] at o; exact (ord_irr o).elim
  · exact h
  · have o := hF _ _ h; rw [← e] at o; exact (ord_irr o).elim

theorem good_start {l : List Nat} {a : Nat} (hl : Min 2 l) (ha : 2 ≤ a ∨ l = []) (m : Nat) : Good ⟨l, a, m, []⟩ :=
  ⟨hl, ha, by simp [Min], .inr rfl⟩

/-- **Few starts end.**  For every left side `l`, `a`: of all `x`, fewer than `4^(R + 1)` end from `(l, a, x)` within `R + 1` turns. -/
theorem few (l : List Nat) (a : Nat) (hl : Min 2 l) (ha : 2 ≤ a ∨ l = []) (R : Nat) :
    ∃ L : List Nat, L.length < 4 ^ (R + 1) ∧ ∀ x, Ends turn R ⟨l, a, x, []⟩ → x ∈ L :=
  few_of (fun x => ⟨l, a, x, []⟩)
    (fun _ _ h => ⟨good_start hl ha _, le_refl l, Nat.le_refl a, Nat.le_of_lt h, trivial, .inr (.inr h)⟩) R

theorem min_mid {A B : List Nat} (hA : Min 2 A) (hB : Min 2 B) (x : Nat) : Min 2 (A ++ (x + 2) :: B) := by
  intro y h
  rcases List.mem_append.mp h with h | h
  · exact hA y h
  · exact min_cons.mpr ⟨by omega, hB⟩ y h

/-- The same with any one block of the left list varied. -/
theorem few_left (A B : List Nat) (a m : Nat) (hA : Min 2 A) (hB : Min 2 B) (ha : 2 ≤ a) (R : Nat) :
    ∃ L : List Nat, L.length < 4 ^ (R + 1) ∧ ∀ x, Ends turn R ⟨A ++ (x + 2) :: B, a, m, []⟩ → x ∈ L :=
  few_of (fun x => ⟨A ++ (x + 2) :: B, a, m, []⟩)
    (fun _ _ h => ⟨good_start (min_mid hA hB _) (.inl ha) _, le_mid (by omega) B A, Nat.le_refl a, Nat.le_refl m, trivial,
      .inl (lt_mid (by omega) B A)⟩) R

/-! ## The turns are runs of the halving map -/

/-- Blocks with an empty block between any two. -/
def pad : List Nat → List Nat
  | [] => []
  | [y] => [y]
  | y :: z :: ys => y :: 0 :: pad (z :: ys)

def fr (s : St) : Fr := .hv s.l s.a s.m (pad (1 :: s.ys))

theorem pad_hd (ys : List Nat) : ∃ T, ∀ q', pad (q' :: ys) = q' :: T := by
  cases ys with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons y ys => exact ⟨_, fun _ => rfl⟩

theorem iterF_add {α : Type} (next : α → Option α) : ∀ (j k : Nat) {p q r : α}, iterF next j p = some q → iterF next k q = some r →
    iterF next (j + k) p = some r
  | 0, k, p, q, r, h, h' => by cases h; rw [Nat.zero_add]; exact h'
  | j + 1, k, p, q, r, h, h' => by
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [iterF] at h ⊢
    cases e : next p with
    | none => rw [e] at h; cases h
    | some p' => rw [e] at h; exact iterF_add next j k h h'

/-- All rounds of one halving. -/
theorem rounds (l T : List Nat) (e : Nat) : ∀ k a q, iterF nxt k (.hv l a (2 * k + e) (q :: T)) = some (.hv l (a + k) e ((q + k) :: T))
  | 0, a, q => by simp [iterF]
  | k + 1, a, q => by
    have h := rounds l T e k (a + 1) (q + 1)
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by omega]
    show iterF nxt k (.hv l (a + 1) (2 * k + e) ((q + 1) :: T)) = _
    rw [h, show a + 1 + k = a + (k + 1) by omega, show q + 1 + k = q + (k + 1) by omega]

theorem halved (l : List Nat) (a m : Nat) (ys : List Nat) :
    iterF nxt (m / 2) (fr ⟨l, a, m, ys⟩) = some (.hv l (a + m / 2) (m % 2) (pad ((m / 2 + 1) :: ys))) := by
  obtain ⟨T, h⟩ := pad_hd ys
  have r := rounds l T (m % 2) (m / 2) a 1
  rw [show 2 * (m / 2) + m % 2 = m by omega, Nat.add_comm 1] at r
  simp only [fr, h]; exact r

theorem nxt_sw (A T : List Nat) : ∀ y, nxt (.sw A ((y + 1) :: 0 :: T)) = some (.sw ((y + 1 + 1) :: A) T)
  | 0 => rfl
  | _ + 1 => rfl

theorem nxt_hv (L T : List Nat) (a : Nat) : ∀ q, nxt (.hv L a 0 ((q + 1 + 1) :: 0 :: T)) = some (.sw ((q + 1 + 1) :: (a + 4) :: L) T)
  | 0 => by cases a <;> rfl
  | _ + 1 => by cases a <;> rfl

theorem sweep : ∀ (ys A : List Nat) (y : Nat), 1 ≤ y → Min 1 ys → ∃ j, 0 < j ∧ iterF nxt j (.sw A (pad (y :: ys))) = some (fr (swp A y ys))
  | [], A, 1, _, _ => ⟨1, by omega, rfl⟩
  | [], A, y + 2, _, _ => ⟨1, by omega, rfl⟩
  | z :: ys, A, y + 1, _, h => by
    obtain ⟨j, hj, i⟩ := sweep ys ((y + 1 + 1) :: A) z (min_cons.mp h).1 (min_cons.mp h).2
    refine ⟨1 + j, by omega, iterF_add nxt 1 j ?_ i⟩
    simp only [iterF, pad, nxt_sw]; rfl

/-- **A turn is a run of the halving map.** -/
theorem turn_iter {s t : St} (g : Good s) (h : turn s = some t) : ∃ j, 0 < j ∧ iterF nxt j (fr s) = some (fr t) := by
  obtain ⟨l, a, m, ys⟩ := s
  have r := halved l a m ys
  obtain ⟨-, -, g₃, -⟩ := g
  simp only at g₃
  simp only [turn] at h
  split at h
  · rename_i e
    split at h
    · cases h
    · cases h
      obtain ⟨b, hb⟩ : ∃ b, a + m / 2 = b + 1 := ⟨a + m / 2 - 1, by omega⟩
      rw [e, hb] at r
      refine ⟨m / 2 + 1, by omega, iterF_add nxt _ 1 r ?_⟩
      simp only [iterF, hb]; rfl
  · rename_i e
    rw [show m % 2 = 0 by omega] at r
    split at h
    · split at h
      · rename_i z
        cases h
        obtain rfl : m = 0 := z
        exact ⟨1, by omega, rfl⟩
      · cases h
        refine ⟨m / 2 + 1, by omega, iterF_add nxt _ 1 r ?_⟩
        obtain ⟨k, hk⟩ : ∃ k, m / 2 = k + 1 := ⟨m / 2 - 1, by omega⟩
        rw [hk]
        cases k with
        | zero => rfl
        | succ k => rfl
    · rename_i y ys
      split at h
      · cases h
      · cases h
        obtain ⟨j, hj, i⟩ := sweep ys ((m / 2 + 1) :: (a + m / 2 + 4) :: l) y (min_cons.mp g₃).1 (min_cons.mp g₃).2
        refine ⟨m / 2 + (1 + j), by omega, iterF_add nxt _ _ r (iterF_add nxt 1 j ?_ i)⟩
        obtain ⟨k, hk⟩ : ∃ k, m / 2 = k + 1 := ⟨m / 2 - 1, by omega⟩
        simp only [hk, iterF, pad, nxt_hv]; rfl

theorem reach (j : Nat) (p q : Fr) (h : iterF nxt j p = some q) : ∃ n, j ≤ n ∧ steps n p.cfg = some q.cfg :=
  reach_iterF trans Fr.cfg nxt (fun _ => True) (fun p p' _ h => nxt_sound p p' h) (fun _ _ _ _ => trivial) j p q trivial h

/-- **From every other start the machine runs on**, for at least `R` steps. -/
theorem runs : ∀ (R : Nat) (s : St), Good s → ¬ Ends turn R s → ∃ n c, R ≤ n ∧ steps n (fr s).cfg = some c
  | 0, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | R + 1, s, g, h => by
    cases e : turn s with
    | none => exact (h (.inl e)).elim
    | some t =>
      obtain ⟨j, hj, i⟩ := turn_iter g e
      obtain ⟨n, hn, p⟩ := reach j _ _ i
      obtain ⟨k, c, hk, p'⟩ := runs R t (good_turn g e) fun x => h (.inr ⟨t, e, x⟩)
      exact ⟨n + k, c, by omega, steps_seq trans p p'⟩

/-- The end that matters: `l = []`, `a = 0`, `m = 1` halts. -/
theorem one_halts (ys : List Nat) : TM.Halts trans (fr ⟨[], 0, 1, ys⟩).cfg := nxt_halts _ rfl

/-- `2^k` steps of the map, arranged so that the kernel can compute many of them. -/
def dbl : Nat → Fr → Option Fr
  | 0, f => nxt f
  | k + 1, f => (dbl k f).bind (dbl k)

theorem dbl_iter : ∀ (k : Nat) (p q : Fr), dbl k p = some q → iterF nxt (2 ^ k) p = some q
  | 0, p, q, h => by simp only [dbl] at h; simp only [Nat.pow_zero, iterF, h]; rfl
  | k + 1, p, q, h => by
    simp only [dbl] at h
    cases e : dbl k p with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by omega]
      exact iterF_add nxt _ _ (dbl_iter k p r e) (dbl_iter k r q h)

def chain : List Nat → Fr → Option Fr
  | [], f => some f
  | k :: ks, f => (dbl k f).bind (chain ks)

theorem chain_iter : ∀ (ks : List Nat) (p q : Fr), chain ks p = some q → ∃ n, iterF nxt n p = some q
  | [], _, _, h => ⟨0, h⟩
  | k :: ks, p, q, h => by
    simp only [chain] at h
    cases e : dbl k p with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      obtain ⟨n, i⟩ := chain_iter ks r q h
      exact ⟨_, iterF_add nxt _ _ (dbl_iter k p r e) i⟩

deriving instance DecidableEq for Fr

/-- After `17224 = 2^14 + 2^9 + 2^8 + 2^6 + 2^3` steps of the map, the run from blank tape comes to the start
`(l, a, m) = ([244, 247, 5], 187, 81)`. -/
theorem real_start : ∃ n, steps n init = some (fr ⟨[244, 247, 5], 187, 81, []⟩).cfg := by
  obtain ⟨j, h⟩ := chain_iter [14, 9, 8, 6, 3] (.hv [] 0 0 [1]) (fr ⟨[244, 247, 5], 187, 81, []⟩) (by decide +kernel)
  obtain ⟨n, -, p⟩ := reach j _ _ h
  exact ⟨10 + n, steps_seq trans start10 p⟩

#print axioms few
#print axioms few_left
#print axioms runs
#print axioms real_start

end H40644.Few
