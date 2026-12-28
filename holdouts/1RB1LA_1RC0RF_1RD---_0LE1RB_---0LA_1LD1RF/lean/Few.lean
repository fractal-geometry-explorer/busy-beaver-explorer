import BlockMap
import TM.History

/-! # Few starting lists lead to a halt

A state of the block map `next` (`BlockMap.lean`) is a pair of lists `(L, R)`, the numbers of the blocks left and right of the head, and both lists can
grow for ever.  Here one number of the left list is varied, whichever one, and all others are fixed.

**The order.** Take two states with lists of the same lengths, where every number of the first is at most the number of the second, and the left lists differ
(`Ord`).  If both make the same kind of move (`kind`, four kinds), the same holds after the move, because halving the first number passes the difference on to its
left neighbour (`ord_step`).  A halt needs the left list `[0]` (`stop_form`), so two states in order do not both halt, and at most one start belongs to each
history.

**`few`**: for all lists `A`, `B`, `R` (if `A` is not empty, its first number must not be 0) and every `n`: of all `x`, fewer than `5^(n + 1)` halt from
`(A ++ (x + 1) :: B, R)` within `n + 1` moves.  `halts` and `runs` say what this means for the machine.  Its run from blank tape comes to `([2], [])`, that is `A = []`, `x = 1`,
`B = []`, `R = []`.

A number of the right list cannot be varied in this way: `([1], b :: R)` halts for all `b` and `R` (`right_free`).
-/

set_option autoImplicit false

namespace H118184.Few

open TM TM.History

/-! ## The order on lists -/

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

/-- Adding to the first number.  An empty list stays empty only if nothing is added. -/
theorem le_add : ∀ {L L' : List Nat} {k k' : Nat}, Le L L' → k ≤ k' → (L = [] → k = 0 → k' = 0) → Le (add k L) (add k' L')
  | [], [], k, k', _, h, z => by
    unfold add
    by_cases e : k = 0
    · rw [ite_eq_left e, ite_eq_left (z rfl e)]; trivial
    · rw [ite_eq_right e, ite_eq_right (by omega)]; exact ⟨by omega, trivial⟩
  | _ :: _, _ :: _, _, _, ⟨h, h'⟩, l, _ => ⟨Nat.add_le_add h l, h'⟩

theorem lt_add : ∀ {L L' : List Nat} {k k' : Nat}, Le L L' → k ≤ k' → 1 ≤ k → (Lt L L' ∨ k < k') → Lt (add k L) (add k' L')
  | [], [], k, k', _, _, p, u => by
    have u : k < k' := u.resolve_left id
    unfold add
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact .inl (by omega)
  | _ :: _, _ :: _, _, _, ⟨h, _⟩, l, _, u => by
    rcases u with (u | u) | u
    · exact .inl (by omega)
    · exact .inr u
    · exact .inl (by omega)

theorem le_pour : ∀ {R R' L L' : List Nat}, Le R R' → Le L L' → Le (pour R L) (pour R' L')
  | [], [], _, _, _, h => h
  | a :: _, b :: _, L, L', ⟨h, h'⟩, k => le_pour (L := a :: L) (L' := b :: L') h' ⟨h, k⟩

theorem lt_pour : ∀ {R R' L L' : List Nat}, Le R R' → Lt L L' → Lt (pour R L) (pour R' L')
  | [], [], _, _, _, h => h
  | a :: _, b :: _, L, L', ⟨_, h'⟩, k => lt_pour (L := a :: L) (L' := b :: L') h' (.inr k)

/-! ## The order on states -/

/-- The same lengths, `s` entry by entry at most `t`, and different left lists. -/
def Ord (s t : S) : Prop := Inv s ∧ Le s.1 t.1 ∧ Lt s.1 t.1 ∧ Le s.2 t.2

theorem ord_irr {s : S} : ¬ Ord s s := fun h => lt_irrefl _ h.2.2.1

/-- The kind of a move. -/
def kind : S → Nat
  | ([], _) => 0
  | (a :: _, R) =>
    if a % 2 = 1 then (if R = [] ∧ a = 1 then 0 else 1)
    else match add (a / 2) R with
      | [] => 2
      | [0] => 2
      | 1 :: _ => 0
      | _ => 3

theorem kind_lt (s : S) : kind s < 4 := by
  unfold kind
  repeat' split
  all_goals omega

/-- The moves by kind. -/
def Row (a : Nat) (L R : List Nat) (k : Nat) (o : S) : Prop :=
  (k = 0 ∧ a = 1 ∧ R = [] ∧ o = (add 1 L, [0])) ∨
  (k = 1 ∧ a % 2 = 1 ∧ (R = [] → a ≠ 1) ∧ o = (add (a / 2 + 1) L, 0 :: add (a / 2) R)) ∨
  (k = 2 ∧ a = 0 ∧ R = [] ∧ o = (add 3 L, [])) ∨
  (k = 2 ∧ a = 2 ∧ R = [] ∧ o = (add 7 L, [])) ∨
  (k = 2 ∧ a = 0 ∧ R = [0] ∧ o = (add 6 L, [])) ∨
  (k = 0 ∧ a % 2 = 0 ∧ ∃ X, add (a / 2) R = 1 :: X ∧ o = (add (a / 2 + 4) L, add 1 X)) ∨
  (k = 3 ∧ a % 2 = 0 ∧ ∃ d X, add (a / 2) R = (d + 2) :: X ∧ o = (pour X (d :: add (a / 2 + 4) L), [0]))

theorem rows (a : Nat) (L R : List Nat) (o : S) (h : next (a :: L, R) = some o) : Row a L R (kind (a :: L, R)) o := by
  simp only [next] at h
  simp only [kind]
  by_cases ha : a % 2 = 1
  · rw [ite_eq_left ha] at h ⊢
    cases h
    by_cases z : R = [] ∧ a = 1
    · rw [ite_eq_left z]
      obtain ⟨rfl, rfl⟩ := z
      exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right z]
      exact .inr (.inl ⟨rfl, ha, fun e e' => z ⟨e, e'⟩, rfl⟩)
  · rw [ite_eq_right ha] at h ⊢
    split at h
    · rename_i e
      cases h
      cases R with
      | nil =>
        simp only [add] at e
        split at e
        · obtain rfl : a = 0 := by omega
          exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
        · cases e
      | cons b R => cases e
    · rename_i e
      cases h
      rw [e]
      cases R with
      | nil =>
        simp only [add] at e
        split at e
        · cases e
        · simp only [List.cons.injEq, and_true] at e
          obtain rfl : a = 2 := by omega
          exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))
      | cons b R =>
        simp only [add, List.cons.injEq] at e
        obtain ⟨e, rfl⟩ := e
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))
    · cases h
    · rename_i X e
      cases h
      rw [e]
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, X, e, rfl⟩)))))
    · rename_i d X e
      cases h
      rw [e]
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, by omega, d, X, e, rfl⟩)))))

/-- **One move keeps two states in order, and not both halt.** -/
theorem ord_step {s t : S} (o : Ord s t) (hk : kind s = kind t) :
    (next s = none → next t = none → False) ∧ ∀ s' t', next s = some s' → next t = some t' → Ord s' t' := by
  constructor
  · intro h h'
    obtain ⟨i, l, u, r⟩ := o
    obtain ⟨e, R, rfl⟩ := stop_form i h
    obtain ⟨T, R'⟩ := t
    match T, l, u with
    | [b], _, u =>
      have hb : 0 < b := u.resolve_right id
      match R', r with
      | c :: d :: R', _ =>
        simp only [next] at h'
        split at h'
        · cases h'
        · simp only [add] at h'
          split at h' <;> first | cases h' | skip
          rename_i e'
          simp only [List.cons.injEq] at e'
          omega
  · intro s' t' h h'
    refine ⟨inv_next s s' h, ?_⟩
    obtain ⟨i, l, u, r⟩ := o
    obtain ⟨S₁, R⟩ := s
    obtain ⟨T₁, R'⟩ := t
    match S₁, T₁, l, u with
    | a :: L, b :: L', ⟨l₁, l₂⟩, u =>
      simp only at r
      have v : Lt L L' ∨ a < b := u.symm
      have q : a / 2 ≤ b / 2 := by omega
      have g := rows a L R s' h
      have g' := rows b L' R' t' h'
      rw [← hk] at g'
      generalize kind (a :: L, R) = k at g g'
      clear hk h h' u i
      have more : ∀ c c', a / 2 + c ≤ b / 2 + c' → 1 ≤ a / 2 + c → (a < b → a / 2 + c < b / 2 + c') →
          Le (add (a / 2 + c) L) (add (b / 2 + c') L') ∧ Lt (add (a / 2 + c) L) (add (b / 2 + c') L') := fun c c' p p₁ p₂ =>
        ⟨le_add l₂ p (by omega), lt_add l₂ p p₁ (v.imp id p₂)⟩
      rcases g with ⟨k₁, ha, hR, rfl⟩ | ⟨k₁, ha, hR, rfl⟩ | ⟨k₁, rfl, rfl, rfl⟩ | ⟨k₁, rfl, rfl, rfl⟩ | ⟨k₁, rfl, rfl, rfl⟩ | ⟨k₁, ha, X, hX, rfl⟩ |
          ⟨k₁, ha, d, X, hX, rfl⟩ <;>
        rcases g' with ⟨k₂, hb, hR', rfl⟩ | ⟨k₂, hb, hR', rfl⟩ | ⟨k₂, rfl, rfl, rfl⟩ | ⟨k₂, rfl, rfl, rfl⟩ | ⟨k₂, rfl, rfl, rfl⟩ | ⟨k₂, hb, Y, hY, rfl⟩ |
          ⟨k₂, hb, e, Y, hY, rfl⟩ <;> first | (exfalso; omega) | (exfalso; exact r) | skip
      · obtain rfl := ha
        obtain rfl := hb
        have m := more 1 1 (by omega) (by omega) (by omega)
        exact ⟨m.1, m.2, le_refl _⟩
      · obtain rfl := ha
        subst hR
        match R', r with
        | [], _ =>
          simp only [add] at hY
          split at hY
          · cases hY
          · simp only [List.cons.injEq] at hY
            obtain ⟨hY, rfl⟩ := hY
            have m := more 1 4 (by omega) (by omega) (by omega)
            exact ⟨m.1, m.2, le_refl _⟩
      · have m := more 1 1 (by omega) (by omega) (by omega)
        refine ⟨m.1, m.2, Nat.le_refl _, le_add r q fun e z => ?_⟩
        have := hR e
        omega
      · have m := more 3 3 (by omega) (by omega) (by omega)
        exact ⟨m.1, m.2, trivial⟩
      · have m := more 3 6 (by omega) (by omega) (by omega)
        exact ⟨m.1, m.2, trivial⟩
      · have m := more 6 6 (by omega) (by omega) (by omega)
        exact ⟨m.1, m.2, trivial⟩
      · have m := more 6 6 (by omega) (by omega) (by omega)
        exact ⟨m.1, m.2, trivial⟩
      · subst hR'
        obtain rfl : a = 0 := by omega
        match R, r with
        | [], _ => cases hX
      · have m := more 4 4 (by omega) (by omega) (by omega)
        have c := le_add r q fun e z => by subst e; rw [z] at hX; cases hX
        rw [hX, hY] at c
        exact ⟨m.1, m.2, le_add c.2 (Nat.le_refl _) (by omega)⟩
      · have m := more 4 4 (by omega) (by omega) (by omega)
        have c := le_add r q fun e z => by subst e; rw [z] at hX; cases hX
        rw [hX, hY] at c
        have w : d ≤ e := by have := c.1; omega
        exact ⟨le_pour c.2 ⟨w, m.1⟩, lt_pour c.2 (.inr m.2), le_refl _⟩

/-! ## Few starts -/

theorem start_inv (A B R : List Nat) (hA : A.headD 1 ≠ 0) (x : Nat) : Inv (A ++ (x + 1) :: B, R) := by
  refine ⟨by simp, fun L e R' h => ?_⟩
  simp only [Prod.mk.injEq] at h
  cases A with
  | nil => simp at h
  | cons a A => simp only [List.cons_append, List.cons.injEq] at h; exact (hA h.1.1).elim

theorem start_ord (A B R : List Nat) (hA : A.headD 1 ≠ 0) {x z : Nat} (h : x < z) :
    Ord (A ++ (x + 1) :: B, R) (A ++ (z + 1) :: B, R) :=
  ⟨start_inv A B R hA x, le_mid (by omega) B A, lt_mid (by omega) B A, le_refl R⟩

/-- **Few starting lists lead to a halt.**  For all lists `A`, `B`, `R`, where `A` does not begin with 0, and every `n`: of all `x`, fewer than
`5^(n + 1)` halt from `(A ++ (x + 1) :: B, R)` within `n + 1` moves. -/
theorem few (A B R : List Nat) (hA : A.headD 1 ≠ 0) (n : Nat) :
    ∃ L : List Nat, L.length < 5 ^ (n + 1) ∧ ∀ x, Ends next n (A ++ (x + 1) :: B, R) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := next) Ord ord_irr kind_lt ord_step n (fun s => ∃ x, s = (A ++ (x + 1) :: B, R)) (by
    rintro s t ⟨x, rfl⟩ ⟨z, rfl⟩
    rcases Nat.lt_trichotomy x z with h | rfl | h
    · exact .inr (.inl (start_ord A B R hA h))
    · exact .inl rfl
    · exact .inr (.inr (start_ord A B R hA h)))
  refine ⟨L.map fun s => s.1.getD A.length 0 - 1, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun x h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨x, rfl⟩, h⟩, by simp⟩

/-- A number on the right cannot be varied: this start halts for every `b` and `R`. -/
theorem right_free (b : Nat) (R : List Nat) : Ends next 1 ([1], b :: R) := .inr ⟨([0], 0 :: b :: R), rfl, rfl⟩

/-! ## The machine -/

theorem link {s t : S} (h : next s = some t) : ∃ n, 0 < n ∧ steps n (conf s) = some (conf t) := by
  have l := step_rel s _ rfl
  rw [h] at l
  obtain ⟨c, ⟨n, p⟩, rfl⟩ := l
  exact ⟨n + 1, by omega, p⟩

/-- A start that ends halts on the machine. -/
theorem halts : ∀ (n : Nat) (s : S), Ends next n s → Halts trans (conf s)
  | 0, s, h => by
    have l := step_rel s _ rfl
    rw [show next s = none from h] at l
    exact l
  | n + 1, s, h => by
    rcases h with h | ⟨t, e, h⟩
    · exact halts 0 s h
    · obtain ⟨m, -, p⟩ := link e
      exact Halts.pre ⟨m, p⟩ (halts n t h)

/-- **From every other start the machine runs on**, for at least `n` steps. -/
theorem runs (n : Nat) (s : S) (h : ¬ Ends next n s) : ∃ m c, n ≤ m ∧ steps m (conf s) = some c :=
  runs_all (δ := trans) (enc := conf) (fun e => link e) n s h

#print axioms few
#print axioms halts
#print axioms runs

end H118184.Few
