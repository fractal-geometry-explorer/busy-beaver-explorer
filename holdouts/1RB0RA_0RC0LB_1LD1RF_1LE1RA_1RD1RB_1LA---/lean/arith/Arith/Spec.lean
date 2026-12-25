import Arith.Defs

/-! # What the segments and the producer states mean -/

namespace H97509

/-- `a` is about `f * 2^e * B`, for the `B` between `lo` and `hi` -/
def Bl (lo hi f e a : Nat) : Prop := f * 2^e * lo ≤ a ∧ a ≤ f * 2^e * hi

/-- `k` pairs of blocks -/
def Cl (lo hi q : Nat) : Nat → Nat → List Nat → Prop
  | _, 0, l => l = []
  | e, k+1, l => ∃ a b l', l = a :: b :: l' ∧ Bl lo hi 3 e a ∧ Bl lo hi 1 (e+2) b ∧ a % 2 = q ∧ b % 2 = q ∧ Cl lo hi q (e+3) k l'

/-- the blocks that a list of segments describes, front first -/
def Qs (lo hi : Nat) : List Seg → List Nat → Prop
  | [], l => l = []
  | .one f e q :: ss, l => ∃ a l', l = a :: l' ∧ Bl lo hi f e a ∧ a % 2 = q ∧ Qs lo hi ss l'
  | .climb e k q :: ss, l => ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Cl lo hi q e k l₁ ∧ Qs lo hi ss l₂

/-- the producer state `t` describes the numbers `s`, which are at a tied state (after an `up`) -/
structure Match (t : PS) (s : Nums) : Prop where
  m : s.m = t.m
  j : s.j = t.j
  tied : s.N + 1 = s.r.sum + s.j
  sum : Bl t.lo t.hi 1 t.e s.r.sum
  par : s.r.sum % 2 = t.ps
  queue : ∃ D, s.r = t.L ++ D ∧ Qs t.lo t.hi t.segs.reverse D

/-- to be proved -/
def PstepSound : Prop := ∀ t t' s, pstep t = some t' → Match t s → ∃ s', Rounds s s' ∧ Match t' s'

end H97509
