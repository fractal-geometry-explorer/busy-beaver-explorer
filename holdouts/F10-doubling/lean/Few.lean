import Doubling
import TM.History
import TM.MapOrbit

/-! # Few starting lists lead to a halt

The frame map `nxt` of `Doubling.lean` works on lists of blocks that grow for ever.  Here one entry of the starting list is varied, whichever one, and the
others are fixed.

**Turns.** A state `St` is a frame `hv l a m 0 ys`: the block of `m` ones is to be halved, `a` is the block on its left, `l` are the blocks further left and
`ys` the blocks already done on the right.  One turn halves the block (`m / 2` rounds of `nxt`) and goes on to the next block to be halved, through a new
record if `m` is even.

**The order.** Take two states with lists of the same lengths, where every entry of the first is at most the entry of the second, and not all of `l`, `a`, `m`
are equal (`Ord`).  If both make the same kind of turn (`m` odd; `m` even, at least 2; `m = 0`), the same holds after the turn, because halving passes the
difference on to the left (`ord_step`).  A halt needs `l = []`, `a = 0` and `m = 1`, which cannot hold in both.  So two starts with the same history cannot
both halt.

**`few`**: for all lists `A`, `B` of positive numbers and every `R`: of all `x`, fewer than `4^(R + 1)` lead from the record `A ++ (x + 2) :: B` to a halt
within `R + 1` halvings.  `haltsX`, `haltsY`, `runsX` and `runsY` say what this means for the two machines.  Their runs from blank tape come to the record
`[3, 1]`, that is `A = []`, `x = 1`, `B = [1]`.
-/

set_option autoImplicit false

namespace F10.Few

open TM TM.History

/-! ## Turns -/

structure St where
  l : List Nat
  a : Nat
  m : Nat
  ys : List Nat

/-- The first halving after a record: the trailing blocks of one 1 are passed over. -/
def opn (l : List Nat) : Option St :=
  match (lead1 l).2 with
  | (b + 2) :: l' => some ⟨l'.tail, l'.headD 0, b, List.replicate (lead1 l).1 1⟩
  | _ => none

/-- One block halved. -/
def turn (s : St) : Option St :=
  if s.m % 2 = 0 then opn (s.ys.reverse ++ (s.m / 2 + 1) :: (s.a + s.m / 2 + 2) :: bump s.l)
  else if s.a + s.m / 2 = 0 then none
  else some ⟨s.l.tail, s.l.headD 0, s.a + s.m / 2 - 1, (s.m / 2 + 2) :: s.ys⟩

/-! ## The order on lists -/

/-- Entry by entry at most, and 1 only against 1. -/
def Le : List Nat → List Nat → Prop
  | [], [] => True
  | x :: l, y :: l' => (1 ≤ x ∧ x ≤ y ∧ (y = 1 ∨ 2 ≤ x)) ∧ Le l l'
  | _, _ => False

/-- Some entry is smaller. -/
def Lt : List Nat → List Nat → Prop
  | x :: l, y :: l' => x < y ∨ Lt l l'
  | _, _ => False

theorem le_append : ∀ {A A' B B' : List Nat}, Le A A' → Le B B' → Le (A ++ B) (A' ++ B')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h, h'⟩, k => ⟨h, le_append h' k⟩

theorem lt_append : ∀ {A A' B B' : List Nat}, Le A A' → Lt B B' → Lt (A ++ B) (A' ++ B')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨_, h'⟩, k => .inr (lt_append h' k)

theorem le_reverse : ∀ {A A' : List Nat}, Le A A' → Le A.reverse A'.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, h'⟩ => by
    rw [List.reverse_cons, List.reverse_cons]
    exact le_append (le_reverse h') ⟨h, trivial⟩

theorem le_refl : ∀ {A : List Nat}, Pos A → Le A A
  | [], _ => trivial
  | x :: _, h => by
    obtain ⟨a, b⟩ := pos_cons.mp h
    exact ⟨⟨a, Nat.le_refl _, by omega⟩, le_refl b⟩

theorem lt_irrefl : ∀ {A : List Nat}, ¬ Lt A A
  | [], h => h
  | _ :: _, h => h.elim (Nat.lt_irrefl _) lt_irrefl

theorem le_pos : ∀ {A A' : List Nat}, Le A A' → Pos A
  | [], [], _ => pos_nil
  | _ :: _, _ :: _, ⟨h, h'⟩ => pos_cons.mpr ⟨h.1, le_pos h'⟩

theorem le_tail : ∀ {A A' : List Nat}, Le A A' → Le A.tail A'.tail
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨_, h'⟩ => h'

theorem le_head : ∀ {A A' : List Nat}, Le A A' → A.headD 0 ≤ A'.headD 0
  | [], [], _ => Nat.le_refl _
  | _ :: _, _ :: _, ⟨h, _⟩ => h.2.1

theorem lt_split : ∀ {A A' : List Nat}, Lt A A' → A.headD 0 < A'.headD 0 ∨ Lt A.tail A'.tail
  | _ :: _, _ :: _, h => h

theorem le_bump : ∀ {A A' : List Nat}, Le A A' → Le (bump A) (bump A')
  | [], [], _ => ⟨by omega, trivial⟩
  | _ :: _, _ :: _, ⟨h, h'⟩ => ⟨by omega, h'⟩

theorem lt_bump : ∀ {A A' : List Nat}, Lt A A' → Lt (bump A) (bump A')
  | _ :: _, _ :: _, h => h.imp (fun h => by omega) id

/-! ## The order on states -/

/-- `s` is entry by entry at most `t`, and smaller in `l`, `a` or `m`.  The left block of `s` is empty only at the left end. -/
def Ord (s t : St) : Prop := (1 ≤ s.a ∨ s.l = []) ∧ Le s.l t.l ∧ s.a ≤ t.a ∧ s.m ≤ t.m ∧ Le s.ys t.ys ∧ (Lt s.l t.l ∨ s.a < t.a ∨ s.m < t.m)

theorem ord_irr {s : St} : ¬ Ord s s := by
  rintro ⟨-, -, -, -, -, h | h | h⟩
  · exact lt_irrefl h
  · omega
  · omega

/-- The kind of a turn: `m` odd, `m = 0`, or `m` even and at least 2. -/
def kind (s : St) : Nat := if s.m % 2 = 1 then 0 else if s.m = 0 then 1 else 2

theorem kind_lt (s : St) : kind s < 3 := by unfold kind; repeat' split
                                            all_goals omega

theorem opn_one (l : List Nat) : opn (1 :: l) = (opn l).map fun s => ⟨s.l, s.a, s.m, 1 :: s.ys⟩ := by
  simp only [opn, lead1]
  split <;> simp [List.replicate_succ]

/-- Two records in order lead to two states in order, or both to none; then all entries are equal. -/
theorem opn_step : ∀ {A A' : List Nat}, Le A A' → Lt A A' →
    (opn A = none → opn A' = none → False) ∧ ∀ s t, opn A = some s → opn A' = some t → Ord s t
  | x :: l, y :: l', ⟨h, k⟩, u => by
    by_cases hx : x = 1
    · obtain rfl : y = 1 := by omega
      subst hx
      obtain ⟨i, j⟩ := opn_step k (u.resolve_left (Nat.lt_irrefl _))
      rw [opn_one, opn_one]
      constructor
      · intro e e'
        exact i (Option.map_eq_none_iff.mp e) (Option.map_eq_none_iff.mp e')
      · intro s t e e'
        obtain ⟨s', i₁, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨t', i₂, rfl⟩ := Option.map_eq_some_iff.mp e'
        obtain ⟨g, a, b, c, d, f⟩ := j s' t' i₁ i₂
        exact ⟨g, a, b, c, ⟨by omega, d⟩, f⟩
    · obtain ⟨b, rfl⟩ : ∃ b, x = b + 2 := ⟨x - 2, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, y = c + 2 := ⟨y - 2, by omega⟩
      refine ⟨fun e => (by cases e), fun s t e e' => ?_⟩
      cases e; cases e'
      refine ⟨headD_good (le_pos k), le_tail k, le_head k, show b ≤ c by omega, trivial, ?_⟩
      rcases u with u | u
      · exact .inr (.inr (show b < c by omega))
      · rcases lt_split u with u | u
        · exact .inr (.inl u)
        · exact .inl u

/-- **One halving keeps two states in order, and not both halt.** -/
theorem ord_step {s t : St} (o : Ord s t) (hk : kind s = kind t) :
    (turn s = none → turn t = none → False) ∧ ∀ s' t', turn s = some s' → turn t = some t' → Ord s' t' := by
  obtain ⟨l, a, m, ys⟩ := s
  obtain ⟨l', a', m', ys'⟩ := t
  obtain ⟨g, hl, ha, hm, hy, u⟩ := o
  simp only at g hl ha hm hy u
  simp only [kind] at hk
  by_cases e : m % 2 = 0
  · have e' : m' % 2 = 0 := by revert hk; repeat' split
                               all_goals omega
    have z : m' = 0 ∨ 2 ≤ m := by revert hk; repeat' split
                                  all_goals omega
    have r : turn ⟨l, a, m, ys⟩ = opn (ys.reverse ++ (m / 2 + 1) :: (a + m / 2 + 2) :: bump l) := ite_eq_left e
    have r' : turn ⟨l', a', m', ys'⟩ = opn (ys'.reverse ++ (m' / 2 + 1) :: (a' + m' / 2 + 2) :: bump l') := ite_eq_left e'
    rw [r, r']
    refine opn_step (le_append (le_reverse hy) ⟨by omega, by omega, le_bump hl⟩) (lt_append (le_reverse hy) (.inr ?_))
    rcases u with u | u | u
    · exact .inr (lt_bump u)
    · exact .inl (by omega)
    · exact .inl (by omega)
  · have e' : ¬ m' % 2 = 0 := by revert hk; repeat' split
                                 all_goals omega
    have r : turn ⟨l, a, m, ys⟩ = if a + m / 2 = 0 then none else some ⟨l.tail, l.headD 0, a + m / 2 - 1, (m / 2 + 2) :: ys⟩ := ite_eq_right e
    have r' : turn ⟨l', a', m', ys'⟩ = if a' + m' / 2 = 0 then none else some ⟨l'.tail, l'.headD 0, a' + m' / 2 - 1, (m' / 2 + 2) :: ys'⟩ :=
      ite_eq_right e'
    rw [r, r']
    constructor
    · intro h h'
      have z : a' + m' / 2 = 0 := by
        by_cases z : a' + m' / 2 = 0
        · exact z
        · rw [ite_eq_right z] at h'; cases h'
      rcases u with u | u | u
      · rcases g with g | g
        · omega
        · rw [g] at u; exact u
      · omega
      · omega
    · intro s' t' h h'
      by_cases z : a + m / 2 = 0
      · rw [ite_eq_left z] at h; cases h
      by_cases z' : a' + m' / 2 = 0
      · rw [ite_eq_left z'] at h'; cases h'
      rw [ite_eq_right z] at h; cases h
      rw [ite_eq_right z'] at h'; cases h'
      refine ⟨headD_good (le_pos hl), le_tail hl, le_head hl, show a + m / 2 - 1 ≤ a' + m' / 2 - 1 by omega, ⟨by omega, hy⟩, ?_⟩
      rcases u with u | u | u
      · rcases lt_split u with u | u
        · exact .inr (.inl u)
        · exact .inl u
      · exact .inr (.inr (show a + m / 2 - 1 < a' + m' / 2 - 1 by omega))
      · exact .inr (.inr (show a + m / 2 - 1 < a' + m' / 2 - 1 by omega))

/-! ## Few starts -/

/-- The record `rd l` leads to a halt within `R + 1` halvings. -/
def Stops (R : Nat) (l : List Nat) : Prop := ∃ s, opn l = some s ∧ Ends turn R s

theorem start_le {A B : List Nat} (hA : Pos A) (hB : Pos B) {x z : Nat} (h : x < z) :
    Le (A ++ (x + 2) :: B) (A ++ (z + 2) :: B) ∧ Lt (A ++ (x + 2) :: B) (A ++ (z + 2) :: B) :=
  ⟨le_append (le_refl hA) ⟨by omega, le_refl hB⟩, lt_append (le_refl hA) (.inl (by omega))⟩

/-- **Few starting lists lead to a halt.**  For all lists `A` and `B` of positive numbers and every `R`: of all `x`, fewer than `4^(R + 1)` lead
from the record `A ++ (x + 2) :: B` to a halt within `R + 1` halvings. -/
theorem few (A B : List Nat) (hA : Pos A) (hB : Pos B) (R : Nat) :
    ∃ L : List Nat, L.length < 4 ^ (R + 1) ∧ ∀ x, Stops R (A ++ (x + 2) :: B) → x ∈ L := by
  have cmp : ∀ {x z s t}, opn (A ++ (x + 2) :: B) = some s → opn (A ++ (z + 2) :: B) = some t → x < z → Ord s t := fun e e' h =>
    (opn_step (start_le hA hB h).1 (start_le hA hB h).2).2 _ _ e e'
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun s => ∃ x, opn (A ++ (x + 2) :: B) = some s) (by
    rintro s t ⟨x, e⟩ ⟨z, e'⟩
    rcases Nat.lt_trichotomy x z with h | rfl | h
    · exact .inr (.inl (cmp e e' h))
    · rw [e] at e'; cases e'; exact .inl rfl
    · exact .inr (.inr (cmp e' e h)))
  classical
  refine ⟨L.map fun s => if h : ∃ x, opn (A ++ (x + 2) :: B) = some s then h.choose else 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, ?_⟩
  rintro x ⟨s, e, h⟩
  refine List.mem_map.2 ⟨s, b s ⟨⟨x, e⟩, h⟩, ?_⟩
  have w : ∃ x, opn (A ++ (x + 2) :: B) = some s := ⟨x, e⟩
  rw [dite_eq_left w]
  rcases Nat.lt_trichotomy w.choose x with h | h | h
  · exact (ord_irr (cmp w.choose_spec e h)).elim
  · exact h
  · exact (ord_irr (cmp e w.choose_spec h)).elim

/-- Such a record always leads to a halving. -/
theorem opn_some : ∀ (A B : List Nat) (x : Nat), Pos A → ∃ s, opn (A ++ (x + 2) :: B) = some s
  | [], _, _, _ => ⟨_, rfl⟩
  | 0 :: _, _, _, h => by have := (pos_cons.mp h).1; omega
  | 1 :: A, B, x, h => by
    obtain ⟨s, e⟩ := opn_some A B x (pos_cons.mp h).2
    exact ⟨_, by rw [List.cons_append, opn_one, e]; rfl⟩
  | (_ + 2) :: _, _, _, _ => ⟨_, rfl⟩

/-! ## The turns are runs of the frame map -/

def fr (s : St) : Fr := .hv s.l s.a s.m 0 s.ys

theorem opn_nxt {l : List Nat} {s : St} (h : opn l = some s) : nxt (.rd l) = some (fr s) := by
  unfold opn at h
  simp only [nxt]
  split at h
  · rename_i b l' e
    cases h; simp only [e]; rfl
  · cases h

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
theorem rounds (l ys : List Nat) (e : Nat) : ∀ k a q, iterF nxt k (.hv l a (2 * k + e) q ys) = some (.hv l (a + k) e (q + k) ys)
  | 0, a, q => by simp [iterF]
  | k + 1, a, q => by
    have h := rounds l ys e k (a + 1) (q + 1)
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by omega]
    show iterF nxt k (.hv l (a + 1) (2 * k + e) (q + 1) ys) = _
    rw [h, show a + 1 + k = a + (k + 1) by omega, show q + 1 + k = q + (k + 1) by omega]

theorem turn_iter {s t : St} (h : turn s = some t) : ∃ j, 0 < j ∧ iterF nxt j (fr s) = some (fr t) := by
  obtain ⟨l, a, m, ys⟩ := s
  unfold turn at h
  simp only at h
  by_cases e : m % 2 = 0
  · rw [ite_eq_left e] at h
    have r := rounds l ys 0 (m / 2) a 0
    rw [show 2 * (m / 2) + 0 = m by omega, Nat.zero_add] at r
    refine ⟨m / 2 + 2, by omega, iterF_add nxt _ 2 r ?_⟩
    simp only [iterF]
    rw [show nxt (.hv l (a + m / 2) 0 (m / 2) ys) = some (.rd (ys.reverse ++ (m / 2 + 1) :: (a + m / 2 + 2) :: bump l)) from rfl]
    simp only [Option.bind_some, opn_nxt h]
  · rw [ite_eq_right e] at h
    by_cases z : a + m / 2 = 0
    · rw [ite_eq_left z] at h; cases h
    rw [ite_eq_right z] at h; cases h
    have r := rounds l ys 1 (m / 2) a 0
    rw [show 2 * (m / 2) + 1 = m by omega, Nat.zero_add] at r
    refine ⟨m / 2 + 1, by omega, iterF_add nxt _ 1 r ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, a + m / 2 = b + 1 := ⟨a + m / 2 - 1, by omega⟩
    simp only [iterF, hb]
    rfl

/-- A state without a next one: the frame map stops, or the next record has only blocks of one 1. -/
theorem turn_stop {s : St} (h : turn s = none) : ∃ j p, iterF nxt j (fr s) = some p ∧ nxt p = none := by
  obtain ⟨l, a, m, ys⟩ := s
  unfold turn at h
  simp only at h
  by_cases e : m % 2 = 0
  · rw [ite_eq_left e] at h
    have r := rounds l ys 0 (m / 2) a 0
    rw [show 2 * (m / 2) + 0 = m by omega, Nat.zero_add] at r
    refine ⟨m / 2 + 1, _, iterF_add nxt _ 1 r rfl, ?_⟩
    simp only [nxt]
    unfold opn at h
    split at h
    · cases h
    · rename_i x; split
      · rename_i b l' e'; exact (x b l' e').elim
      · rfl
  · rw [ite_eq_right e] at h
    by_cases z : a + m / 2 = 0
    · have r := rounds l ys 1 (m / 2) a 0
      rw [show 2 * (m / 2) + 1 = m by omega, Nat.zero_add, z] at r
      exact ⟨_, _, r, rfl⟩
    · rw [ite_eq_right z] at h; cases h

theorem ends_iter : ∀ (R : Nat) (s : St), Ends turn R s → ∃ j p, iterF nxt j (fr s) = some p ∧ nxt p = none
  | 0, _, h => turn_stop h
  | R + 1, s, h => by
    rcases h with h | ⟨t, e, h⟩
    · exact turn_stop h
    · obtain ⟨j, -, i⟩ := turn_iter e
      obtain ⟨k, p, i', n⟩ := ends_iter R t h
      exact ⟨j + k, p, iterF_add nxt _ _ i i', n⟩

theorem goes_iter : ∀ (R : Nat) (s : St), ¬ Ends turn R s → ∃ j p, R ≤ j ∧ iterF nxt j (fr s) = some p
  | 0, s, _ => ⟨0, fr s, Nat.le_refl _, rfl⟩
  | R + 1, s, h => by
    cases e : turn s with
    | none => exact (h (.inl e)).elim
    | some t =>
      obtain ⟨j, hj, i⟩ := turn_iter e
      obtain ⟨k, p, hk, i'⟩ := goes_iter R t fun x => h (.inr ⟨t, e, x⟩)
      exact ⟨j + k, p, by omega, iterF_add nxt _ _ i i'⟩

theorem stops_iter {R : Nat} {l : List Nat} (h : Stops R l) : ∃ j p, iterF nxt j (.rd l) = some p ∧ nxt p = none := by
  obtain ⟨s, e, h⟩ := h
  obtain ⟨j, p, i, n⟩ := ends_iter R s h
  exact ⟨j + 1, p, by simp only [iterF, opn_nxt e]; exact i, n⟩

theorem runs_iter {R : Nat} {A B : List Nat} {x : Nat} (hA : Pos A) (h : ¬ Stops R (A ++ (x + 2) :: B)) :
    ∃ j p, R ≤ j ∧ iterF nxt j (.rd (A ++ (x + 2) :: B)) = some p := by
  obtain ⟨s, e⟩ := opn_some A B x hA
  obtain ⟨j, p, hj, i⟩ := goes_iter R s fun h' => h ⟨s, e, h'⟩
  exact ⟨j + 1, p, by omega, by simp only [iterF, opn_nxt e]; exact i⟩

/-! ## The two machines -/

theorem haltsX {R : Nat} {l : List Nat} (g : Pos l) (h : Stops R l) : Halts H25221.trans (cX (.rd l)) := by
  obtain ⟨j, p, i, n⟩ := stops_iter h
  obtain ⟨m, -, s⟩ := reach_iterF H25221.trans cX nxt Good soundX good_next j (.rd l) p g i
  exact Halts.pre ⟨m, s⟩ (stopX p (iterF_good nxt Good good_next j (.rd l) p g i) n)

theorem haltsY {R : Nat} {l : List Nat} (g : Pos l) (h : Stops R l) : Halts H78424.trans (cY (.rd l)) := by
  obtain ⟨j, p, i, n⟩ := stops_iter h
  obtain ⟨m, -, s⟩ := reach_iterF H78424.trans cY nxt Good soundY good_next j (.rd l) p g i
  exact Halts.pre ⟨m, s⟩ (stopY p (iterF_good nxt Good good_next j (.rd l) p g i) n)

theorem pos_start {A B : List Nat} (hA : Pos A) (hB : Pos B) (x : Nat) : Pos (A ++ (x + 2) :: B) :=
  pos_append.mpr ⟨hA, pos_cons.mpr ⟨by omega, hB⟩⟩

/-- **From every other start the machines run on**, for at least `R` steps. -/
theorem runsX (R : Nat) (A B : List Nat) (x : Nat) (hA : Pos A) (hB : Pos B) (h : ¬ Stops R (A ++ (x + 2) :: B)) :
    ∃ n c, R ≤ n ∧ TM.steps H25221.trans n (cX (.rd (A ++ (x + 2) :: B))) = some c := by
  obtain ⟨j, p, hj, i⟩ := runs_iter hA h
  obtain ⟨m, hm, s⟩ := reach_iterF H25221.trans cX nxt Good soundX good_next j (.rd (A ++ (x + 2) :: B)) p (pos_start hA hB x) i
  exact ⟨m, _, by omega, s⟩

theorem runsY (R : Nat) (A B : List Nat) (x : Nat) (hA : Pos A) (hB : Pos B) (h : ¬ Stops R (A ++ (x + 2) :: B)) :
    ∃ n c, R ≤ n ∧ TM.steps H78424.trans n (cY (.rd (A ++ (x + 2) :: B))) = some c := by
  obtain ⟨j, p, hj, i⟩ := runs_iter hA h
  obtain ⟨m, hm, s⟩ := reach_iterF H78424.trans cY nxt Good soundY good_next j (.rd (A ++ (x + 2) :: B)) p (pos_start hA hB x) i
  exact ⟨m, _, by omega, s⟩

#print axioms few
#print axioms haltsX
#print axioms haltsY
#print axioms runsX
#print axioms runsY

end F10.Few
