import LeftEnd

/-!
# How dense a group of h can get

Give every move a weight: 2 for an h, k for `p k`, and −1 for an s.  A stretch of moves has a large weight only when
its h stand close together.  Every block passes the weight on, except for the change of its own length (`balance`).  A usual
block (5, 6 or 2, 3) is 6 or 7 cells long with its 0, so between two times when it is usual it changes the weight by at
most one, and `m` blocks by at most `m` (`chain`).  So a group of `n` h with fewer than `n` moves s in it that comes out
of `m` blocks has at most `m + w` h, where `w` is the weight of the moves that went in (`few`).
-/

namespace H45336

/-- 2 for h, k for `p k`, −1 for s. -/
def Op.wt : Op → Int
  | .s => -1
  | .h => 2
  | .p k => k

def weight (w : List Op) : Int := (w.map Op.wt).sum

/-- The cells of the blocks, each with the 0 after it. -/
def cells (W : List Nat) : Int := ((W.map fun j => j + 1).sum : Nat)

theorem weight_append (u v : List Op) : weight (u ++ v) = weight u + weight v := by simp [weight]

theorem weight_cons (a : Op) (v : List Op) : weight (a :: v) = a.wt + weight v := by simp [weight]

theorem cells_cons (j : Nat) (W : List Nat) : cells (j :: W) = j + 1 + cells W := by
  simp only [cells, List.map_cons, List.sum_cons]; omega

theorem balance_all (f : Nat) :
    (∀ a W w X, ev f a W = some (w, X) → weight w + cells X = a.wt + cells W) ∧
    (∀ r k W w X, evA f r k W = some (w, X) → weight w + cells X = r + k + 1 + cells W) ∧
    (∀ r z W w X, evL f r z W = some (w, X) → weight w + cells X = r + z + 4 + cells W) := by
  induction f with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [ev, evA, evL]
  | succ f ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a W w X h
      match a, W with
      | a, [] => simp only [ev, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [weight, cells]
      | .p k, j :: W =>
        simp only [ev, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [cells_cons, Op.wt, weight, List.map_nil, List.sum_nil]; omega
      | .s, 0 :: W => simp [ev] at h
      | .s, 1 :: W => simp [ev] at h
      | .s, 2 :: W =>
        have := i1 _ _ _ _ (by simpa only [ev] using h)
        simp only [cells_cons, Op.wt] at this ⊢; omega
      | .s, (k + 3) :: W =>
        have := i2 _ _ _ _ _ (by simpa only [ev] using h)
        simp only [cells_cons, Op.wt] at this ⊢; omega
      | .h, 0 :: W => simp [ev] at h
      | .h, (k + 1) :: W =>
        have := i2 _ _ _ _ _ (by simpa only [ev] using h)
        simp only [cells_cons, Op.wt] at this ⊢; omega
    · intro r k W w X h
      match k with
      | 0 =>
        have := i1 _ _ _ _ (by simpa only [evA] using h)
        simp only [Op.wt] at this; omega
      | 1 =>
        simp only [evA, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨v, Y⟩, h, rfl, rfl⟩ := h
        have := i1 _ _ _ _ h
        simp only [cells_cons, Op.wt] at this ⊢; omega
      | z + 2 =>
        simp only [evA] at h
        split at h
        · cases h
        · rename_i v Y hv
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨v', Y'⟩, h, rfl, rfl⟩ := h
          have a := i1 _ _ _ _ hv
          have b := i3 _ _ _ _ _ h
          simp only [weight_append, Op.wt] at a b ⊢; omega
    · intro r z W w X h
      match z with
      | 0 =>
        simp only [evL, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [cells_cons, weight, List.map_nil, List.sum_nil]; omega
      | 1 =>
        simp only [evL, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [cells_cons, weight, List.map_nil, List.sum_nil]; omega
      | z + 2 =>
        simp only [evL] at h
        split at h
        · cases h
        · rename_i v Y hv
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨v', Y'⟩, h, rfl, rfl⟩ := h
          have a := i1 _ _ _ _ hv
          have b := i3 _ _ _ _ _ h
          simp only [weight_append, Op.wt] at a b ⊢; omega

/-- **A block passes the weight on**, except for the change of its own length.  This holds for all words and blocks. -/
theorem balance {f : Nat} {u w : List Op} {W X : List Nat} (h : evW f u W = some (w, X)) :
    weight w + cells X = weight u + cells W := by
  induction u generalizing W w with
  | nil => simp only [evW, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [weight]
  | cons a u ih =>
    simp only [evW] at h
    split at h
    · cases h
    · rename_i v Y hv
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨v', Y'⟩, h, rfl, rfl⟩ := h
      have a := (balance_all f).1 _ _ _ _ hv
      have b := ih h
      simp only [weight_append, weight_cons] at a b ⊢; omega

theorem cells_node (q : Node) : cells q.blocks = 6 + q.level := by cases q <;> rfl

/-- `u` goes into the usual blocks `N`, `w` comes out on their far side, and each of them ends in a usual state. -/
inductive Thru : List Op → List Node → List Op → Prop
  | nil (u : List Op) : Thru u [] u
  | cons {f : Nat} {u v w : List Op} {q p : Node} {N : List Node} :
      evW f u q.blocks = some (v, p.blocks) → Thru v N w → Thru u (q :: N) w

/-- **`m` usual blocks change the weight by at most `m`.** -/
theorem chain {u w : List Op} {N : List Node} (h : Thru u N w) :
    weight w ≤ weight u + N.length ∧ weight u ≤ weight w + N.length := by
  induction h with
  | nil u => simp
  | @cons f u v w q p N h1 _ ih =>
    have b := balance h1
    rw [cells_node, cells_node] at b
    have hq : q.level ≤ 1 := by cases q <;> decide
    have hp : p.level ≤ 1 := by cases p <;> decide
    simp only [List.length_cons]; omega

theorem weight_ge (w : List Op) : 2 * (w.count .h : Int) - w.count .s ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons a w ih =>
    rw [weight_cons]
    cases a <;> simp only [List.count_cons, Op.wt] <;> simp <;> omega

/-- **A limit for dense groups**: if at most as many s as h come out of `m` usual blocks, there are at most `m` more h
than the weight of what went in. -/
theorem few {u w : List Op} {N : List Node} (h : Thru u N w) (d : w.count .s ≤ w.count .h) :
    (w.count .h : Int) ≤ weight u + N.length := by
  have a := (chain h).1
  have b := weight_ge w
  omega

end H45336
