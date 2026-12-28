import Width
import TM.CommonWalk

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: the phase map as a walk on one number

A step of `next` (`Map.lean`) only looks at the last binary digit of a block and at whether blocks are small.  So all blocks and groups can
be kept as `m n + b` with one common number `n`, whose digits are read from the end (`TM/CommonWalk.lean`), and many steps are made at once.
`trS` is `next` on such pairs; it stops where digits are missing, and at the raw steps.
-/

set_option autoImplicit false

namespace H4905.Walk

open TM TM.CommonWalk

inductive Sy where
  | A (bl : List L)
  | S (segs : SideL) (rest : List L)
  | B (segs : SideL) (rest : List L)
  | F (segs : SideL) (T rest : List L)
  | R (segs : SideL) (Rb : List L)
  | T (Lb Rr : List L)

def up (l : L) (k : Nat) : L := ⟨l.m, l.b + k⟩
def dn (l : L) (k : Nat) : L := ⟨l.m, l.b - k⟩
def half (l : L) : L := ⟨l.m / 2, l.b / 2⟩
def tri (l : L) (k : Nat) : L := ⟨k * l.m, k * l.b⟩

/-- The last digit is known and the block is at least `k`. -/
def dig (k : Nat) (x : L) : Bool := decide (x.m % 2 = 0) && ge k x

def addLastL (d : L) : List L → List L
  | [] => []
  | [z] => [add z d 0]
  | y :: z :: t => y :: addLastL d (z :: t)

def drainL (g : L) : List L → List L
  | [] => []
  | [x] => [add x (tri g 3) 0]
  | x :: y :: t => add x (tri g 2) 0 :: addLastL g (y :: t)

def joinL (p : Nat) (D : List L) : List L :=
  match pre p with
  | q :: u => addLastL (cst q) D ++ u.map fun x => cst (x : Nat)
  | [] => D

def validL : List L → Bool
  | [] => true
  | [x] => ge 2 x
  | x :: y :: rs => if x = cst 1 then ge 2 y && validL rs else ge 2 x && validL (y :: rs)

def trA : List L → Option Sy
  | [x] =>
    if dig 4 x then
      if x.b % 2 = 1 then some (.R [(0, up (half x) 1)] [cst 1]) else some (.R [(0, dn (half x) 1)] [cst 1, cst 1, cst 2])
    else none
  | x :: z :: t =>
    if dig 2 x then if x.b % 2 = 1 then some (.S [(0, half x)] (z :: t)) else some (.F [(0, dn (half x) 1)] [cst 4] (z :: t))
    else none
  | [] => none

def trS1 (p : Nat) (g : L) (sg : SideL) : List L → Option Sy
  | [x] =>
    if dig 4 x then
      if x.b % 2 = 0 then some (.R ((1, half x) :: (p, dn g 1) :: sg) [cst 1])
      else some (.R ((1, dn (half x) 1) :: (p, dn g 1) :: sg) [cst 1, cst 1, cst 2])
    else none
  | x :: z :: t =>
    if x = cst 0 then some (.B ((p, g) :: sg) (z :: t))
    else if x = cst 2 then some (.S ((1, cst 0) :: (p, dn g 1) :: sg) (z :: t))
    else if x = cst 3 then some (.F ((p, dn g 1) :: sg) [cst 7, cst 2] (z :: t))
    else if dig 4 x then
      if x.b % 2 = 0 then some (.S ((1, dn (half x) 1) :: (p, dn g 1) :: sg) (z :: t))
      else some (.F ((1, dn (half x) 1) :: (p, dn g 1) :: sg) [cst 4] (z :: t))
    else none
  | [] => none

def trS2 (p : Nat) (g : L) (sg : SideL) : List L → Option Sy
  | x :: z :: t =>
    if dig 6 x then
      if x.b % 2 = 0 then some (.S ((2, dn (half x) 1) :: (p, dn g 1) :: sg) (z :: t))
      else some (.F ((2, dn (half x) 1) :: (p, dn g 1) :: sg) [cst 4] (z :: t))
    else none
  | _ => none

def trB (p : Nat) (g : L) (sg : SideL) : List L → Option Sy
  | [x] =>
    if dig 6 x then
      if x.b % 2 = 0 then some (.R ((3, dn (half x) 2) :: (p, dn g 2) :: sg) [cst 1, cst 1, cst 2])
      else some (.R ((3, half x) :: (p, dn g 2) :: sg) [cst 1])
    else none
  | x :: z :: t =>
    if dig 6 x then
      if x.b % 2 = 0 then some (.F ((3, dn (half x) 2) :: (p, dn g 2) :: sg) [cst 4] (z :: t))
      else some (.S ((3, dn (half x) 1) :: (p, dn g 2) :: sg) (z :: t))
    else none
  | [] => none

def trR0 : List L → Option Sy
  | [x] => if ge 1 x then some (.A [x]) else none
  | q :: u :: w => if ge 1 q then some (.T (u :: w) [q]) else none
  | [] => none

def trR : SideL → List L → Option Sy
  | [], Rb => trR0 Rb
  | (p, g) :: sg, z :: rs =>
    if ge 1 g then
      if ge 1 z && validL rs then
        if p = 0 then match sg with
          | [] => some (.R [] (drainL g (z :: rs)))
          | _ => none
        else if p ≤ 3 then some (.R sg (joinL p (drainL g (z :: rs))))
        else none
      else none
    else if g = cst 0 ∧ p = 0 then match sg with
      | [] => trR0 (z :: rs)
      | _ => none
    else none
  | _, _ => none

def trT : List L → List L → Option Sy
  | [l], s0 :: rs => if ge 2 l then some (.A (dn l 2 :: up s0 1 :: rs)) else none
  | l :: l' :: w, s0 :: rs =>
    if l = cst 1 then
      if ge 2 l' then match w with
        | [] => some (.A (dn l' 2 :: cst 0 :: up s0 1 :: rs))
        | u :: w' => some (.T (u :: w') (dn l' 2 :: cst 0 :: up s0 1 :: rs))
      else none
    else if ge 2 l then some (.T (l' :: w) (dn l 2 :: up s0 1 :: rs))
    else none
  | _, _ => none

/-- `next` on pairs. -/
def trS : Sy → Option Sy
  | .A bl => trA bl
  | .S ((p, g) :: sg) rest =>
    if ge 1 g then trS1 p g sg rest
    else if g = cst 0 ∧ p = 1 then match sg with
      | (p', g') :: sg' => if ge 1 g' then trS2 p' g' sg' rest else none
      | [] => none
    else none
  | .B ((p, g) :: sg) rest => if ge 2 g then trB p g sg rest else none
  | .F segs (t0 :: T') [x] => some (.R segs (add x t0 1 :: T'))
  | .F segs (t0 :: T') (x :: z :: t) => some (.F segs (cst 0 :: add x t0 1 :: T') (z :: t))
  | .R segs Rb => trR segs Rb
  | .T Lb Rr => trT Lb Rr
  | _ => none

def mapS (g : L → L) (s : SideL) : SideL := s.map fun p => (p.1, g p.2)
def allS (g : L → Bool) (s : SideL) : Bool := s.all fun p => g p.2
def lowS (w : L) (s : SideL) : L := s.foldl (fun w p => low w p.2) w
def lowB (w : L) (s : List L) : L := s.foldl low w

def M : Model Sy where
  tr := trS
  map g s := match s with
    | .A bl => .A (bl.map g)
    | .S segs rest => .S (mapS g segs) (rest.map g)
    | .B segs rest => .B (mapS g segs) (rest.map g)
    | .F segs T rest => .F (mapS g segs) (T.map g) (rest.map g)
    | .R segs Rb => .R (mapS g segs) (Rb.map g)
    | .T Lb Rr => .T (Lb.map g) (Rr.map g)
  all g s := match s with
    | .A bl => bl.all g
    | .S segs rest => allS g segs && rest.all g
    | .B segs rest => allS g segs && rest.all g
    | .F segs T rest => allS g segs && T.all g && rest.all g
    | .R segs Rb => allS g segs && Rb.all g
    | .T Lb Rr => Lb.all g && Rr.all g
  least s := match s with
    | .A bl => lowB (cst 0) bl
    | .S segs rest => lowB (lowS (cst 0) segs) rest
    | .B segs rest => lowB (lowS (cst 0) segs) rest
    | .F segs T rest => lowB (lowB (lowS (cst 0) segs) T) rest
    | .R segs Rb => lowB (lowS (cst 0) segs) Rb
    | .T Lb Rr => lowB (lowB (cst 0) Lb) Rr

/-! ## The pairs follow the map -/

inductive EachN (n : Nat) : List L → List Nat → Prop
  | nil : EachN n [] []
  | cons {l : L} {x : Nat} {ls : List L} {xs : List Nat} : V n l x → EachN n ls xs → EachN n (l :: ls) (x :: xs)

inductive Is (n : Nat) : Sy → State → Prop
  | A {bl : List L} {x : List Nat} : EachN n bl x → Is n (.A bl) (.A x)
  | S {s : SideL} {r : List L} {x : CommonWalk.Side} {y : List Nat} : Each n s x → EachN n r y → Is n (.S s r) (.S x y)
  | B {s : SideL} {r : List L} {x : CommonWalk.Side} {y : List Nat} : Each n s x → EachN n r y → Is n (.B s r) (.B x y)
  | F {s : SideL} {t r : List L} {x : CommonWalk.Side} {z y : List Nat} : Each n s x → EachN n t z → EachN n r y → Is n (.F s t r) (.F x z y)
  | R {s : SideL} {r : List L} {x : CommonWalk.Side} {y : List Nat} : Each n s x → EachN n r y → Is n (.R s r) (.R x y)
  | T {l r : List L} {x y : List Nat} : EachN n l x → EachN n r y → Is n (.T l r) (.T x y)

variable {n x y z g : Nat} {a b c d : L} {s : Sy}

theorem vc {n k : Nat} : V n (cst k) k := v_cst.mpr rfl
theorem v_up (v : V n a x) (k : Nat) : V n (up a k) (x + k) := by unfold V up at *; push_cast; omega

theorem dig_ok (hn : 2 ^ 27 ≤ n) {k : Nat} (hk : k ≤ 7) (v : V n a x) (h : dig k a = true) :
    k ≤ x ∧ ((x % 2 : Nat) : Int) = a.b % 2 ∧ V n (half a) (x / 2) := by
  simp only [dig, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨ge_ok hn hk v h.2, v_two v h.1⟩

theorem addLast_ok (vd : V n d y) : ∀ {l : List L} {xs : List Nat}, EachN n l xs → EachN n (addLastL d l) (addLast y xs)
  | [], _, .nil => .nil
  | [_], _, .cons v .nil => .cons (v_add v vd 0) .nil
  | _ :: _ :: _, _, .cons v (.cons w e) => .cons v (addLast_ok vd (.cons w e))

theorem drain_ok (vd : V n d y) {l : List L} {xs : List Nat} (h : EachN n l xs) : EachN n (drainL d l) (drainN y xs) := by
  cases h with
  | nil => exact .nil
  | cons v e =>
    cases e with
    | nil => exact .cons (v_add v (v_mul vd 3) 0) .nil
    | cons w e => exact .cons (v_add v (v_mul vd 2) 0) (addLast_ok vd (.cons w e))

theorem cst_ok : ∀ u : List Nat, EachN n (u.map fun x => cst (x : Nat)) u
  | [] => .nil
  | _ :: u => .cons vc (cst_ok u)

theorem append_ok {l l' : List L} {xs ys : List Nat} (h : EachN n l xs) (h' : EachN n l' ys) : EachN n (l ++ l') (xs ++ ys) := by
  induction h with
  | nil => exact h'
  | cons v _ ih => exact .cons v ih

theorem join_ok (p : Nat) {l : List L} {xs : List Nat} (h : EachN n l xs) : EachN n (joinL p l) (joinP p xs) := by
  unfold joinL joinP
  cases pre p with
  | nil => exact h
  | cons q u => exact append_ok (addLast_ok vc h) (cst_ok u)

theorem valid_ok (hn : 2 ^ 27 ≤ n) : ∀ (l : List L) (xs : List Nat), EachN n l xs → validL l = true → valid xs = true
  | [], _, .nil, _ => rfl
  | [_], _, .cons (x := x) v .nil, h => by
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by have := ge_ok hn (by omega) v h; omega⟩
    rfl
  | a :: b :: rs, _, .cons (x := x) (xs := _) v (.cons (x := y) (xs := zs) w e), h => by
    simp only [validL] at h
    split at h
    · next h1 =>
      have := v_k (k := 1) v h1
      subst this
      simp only [Bool.and_eq_true] at h
      obtain ⟨k, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by have := ge_ok hn (by omega) w h.1; omega⟩
      exact valid_ok hn rs zs e h.2
    · simp only [Bool.and_eq_true] at h
      obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by have := ge_ok hn (by omega) v h.1; omega⟩
      exact valid_ok hn (b :: rs) (y :: zs) (.cons w e) h.2

theorem A_ok (hn : 2 ^ 27 ≤ n) {bl : List L} {xs : List Nat} (h : EachN n bl xs) (e : trA bl = some s) : ∃ f, nextA xs = some f ∧ Is n s f := by
  match bl, xs, h with
  | [], _, _ => cases e
  | [_], [x], .cons v .nil =>
    simp only [trA] at e
    simp only [nextA]
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .R (.cons (v_up h4 1) .nil) (.cons vc .nil)⟩
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, rfl, .R (.cons (v_sub h4 1 (by omega)) .nil) (.cons vc (.cons vc (.cons vc .nil)))⟩
  | _ :: _ :: _, x :: _ :: _, .cons v (.cons w r) =>
    simp only [trA] at e
    simp only [nextA]
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    rw [ite_eq_right (show ¬ x = 1 by omega)]
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .S (.cons h4 .nil) (.cons w r)⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨_, rfl, .F (.cons (v_sub h4 1 (by omega)) .nil) (.cons vc .nil) (.cons w r)⟩

theorem S1_ok (hn : 2 ^ 27 ≤ n) (p : Nat) {sg : SideL} {ys : CommonWalk.Side} {bl : List L} {xs : List Nat} (vg : V n a (g + 1)) (hs : Each n sg ys)
    (h : EachN n bl xs) (e : trS1 p a sg bl = some s) : ∃ f, nextS ((p, g + 1) :: ys) xs = some f ∧ Is n s f := by
  have vg' : V n (dn a 1) g := v_sub vg 1 (by omega)
  match bl, xs, h with
  | [], _, _ => cases e
  | [_], [x], .cons v .nil =>
    simp only [trS1] at e
    simp only [nextS]
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .R (.cons h4 (.cons vg' hs)) (.cons vc .nil)⟩
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, rfl, .R (.cons (v_sub h4 1 (by omega)) (.cons vg' hs)) (.cons vc (.cons vc (.cons vc .nil)))⟩
  | _ :: _ :: _, x :: _ :: _, .cons v (.cons w r) =>
    simp only [trS1] at e
    simp only [nextS]
    split at e
    · next h1 =>
      cases e
      have := v_k (k := 0) v h1
      subst this
      exact ⟨_, rfl, .B (.cons vg hs) (.cons w r)⟩
    split at e
    · next h1 =>
      cases e
      have := v_k (k := 2) v h1
      subst this
      exact ⟨_, rfl, .S (.cons vc (.cons vg' hs)) (.cons w r)⟩
    split at e
    · next h1 =>
      cases e
      have := v_k (k := 3) v h1
      subst this
      exact ⟨_, rfl, .F (.cons vg' hs) (.cons vc (.cons vc .nil)) (.cons w r)⟩
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .S (.cons (v_sub h4 1 (by omega)) (.cons vg' hs)) (.cons w r)⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, rfl, .F (.cons (v_sub h4 1 (by omega)) (.cons vg' hs)) (.cons vc .nil) (.cons w r)⟩

theorem S2_ok (hn : 2 ^ 27 ≤ n) (p : Nat) {sg : SideL} {ys : CommonWalk.Side} {bl : List L} {xs : List Nat} (vg : V n a (g + 1)) (hs : Each n sg ys)
    (h : EachN n bl xs) (e : trS2 p a sg bl = some s) : ∃ f, nextS ((1, 0) :: (p, g + 1) :: ys) xs = some f ∧ Is n s f := by
  have vg' : V n (dn a 1) g := v_sub vg 1 (by omega)
  match bl, xs, h with
  | [], _, _ => cases e
  | [_], _, _ => cases e
  | _ :: _ :: _, x :: _ :: _, .cons v (.cons w r) =>
    simp only [trS2] at e
    simp only [nextS]
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .S (.cons (v_sub h4 1 (by omega)) (.cons vg' hs)) (.cons w r)⟩
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, rfl, .F (.cons (v_sub h4 1 (by omega)) (.cons vg' hs)) (.cons vc .nil) (.cons w r)⟩

theorem B_ok (hn : 2 ^ 27 ≤ n) (p : Nat) {sg : SideL} {ys : CommonWalk.Side} {bl : List L} {xs : List Nat} (vg : V n a (g + 2)) (hs : Each n sg ys)
    (h : EachN n bl xs) (e : trB p a sg bl = some s) : ∃ f, nextB ((p, g + 2) :: ys) xs = some f ∧ Is n s f := by
  have vg' : V n (dn a 2) g := v_sub vg 2 (by omega)
  match bl, xs, h with
  | [], _, _ => cases e
  | [_], [x], .cons v .nil =>
    simp only [trB] at e
    simp only [nextB]
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .R (.cons (v_sub h4 2 (by omega)) (.cons vg' hs)) (.cons vc (.cons vc (.cons vc .nil)))⟩
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, rfl, .R (.cons h4 (.cons vg' hs)) (.cons vc .nil)⟩
  | _ :: _ :: _, x :: _ :: _, .cons v (.cons w r) =>
    simp only [trB] at e
    simp only [nextB]
    split at e
    case isFalse => cases e
    next h1 =>
    obtain ⟨h2, h3, h4⟩ := dig_ok hn (by omega) v h1
    split at e <;> cases e
    · rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, .F (.cons (v_sub h4 2 (by omega)) (.cons vg' hs)) (.cons vc .nil) (.cons w r)⟩
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨_, rfl, .S (.cons (v_sub h4 1 (by omega)) (.cons vg' hs)) (.cons w r)⟩

theorem R0_ok (hn : 2 ^ 27 ≤ n) {bl : List L} {xs : List Nat} (h : EachN n bl xs) (e : trR0 bl = some s) :
    ∃ f, nextR [] xs = some f ∧ nextR [(0, 0)] xs = some f ∧ Is n s f := by
  match bl, xs, h with
  | [], _, _ => cases e
  | [_], [x], .cons v .nil =>
    simp only [trR0] at e
    split at e
    case isFalse => cases e
    next h1 =>
    cases e
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by have := ge_ok hn (by omega) v h1; omega⟩
    exact ⟨_, rfl, rfl, .A (.cons v .nil)⟩
  | _ :: _ :: _, x :: _ :: _, .cons v (.cons w r) =>
    simp only [trR0] at e
    split at e
    case isFalse => cases e
    next h1 =>
    cases e
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by have := ge_ok hn (by omega) v h1; omega⟩
    exact ⟨_, rfl, rfl, .T (.cons w r) (.cons v .nil)⟩

theorem R_ok (hn : 2 ^ 27 ≤ n) {sg : SideL} {ys : CommonWalk.Side} {bl : List L} {xs : List Nat} (hs : Each n sg ys) (h : EachN n bl xs)
    (e : trR sg bl = some s) : ∃ f, nextR ys xs = some f ∧ Is n s f := by
  cases hs with
  | nil => obtain ⟨f, h1, -, h2⟩ := R0_ok hn h e; exact ⟨f, h1, h2⟩
  | @cons p a g sg ys vg hs =>
    cases h with
    | nil => cases e
    | @cons c z rs zs v h =>
      simp only [trR] at e
      split at e
      · next h1 =>
        obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by have := ge_ok hn (by omega) vg h1; omega⟩
        split at e
        case isFalse => cases e
        next h2 =>
        simp only [Bool.and_eq_true] at h2
        obtain ⟨z, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by have := ge_ok hn (by omega) v h2.1; omega⟩
        have h3 := valid_ok hn _ _ h h2.2
        split at e
        · next h4 =>
          subst h4
          split at e
          case h_2 => cases e
          cases e
          cases hs
          simp only [nextR]
          rw [ite_eq_left h3]
          exact ⟨_, rfl, .R .nil (drain_ok vg (.cons v h))⟩
        split at e
        · next h4 h5 =>
          cases e
          have h6 : nextR ((p, g + 1) :: ys) ((z + 1) :: zs) = some (.R ys (joinP p (drainN (g + 1) ((z + 1) :: zs)))) := by
            obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
            simp only [nextR]
            rw [ite_eq_left ⟨h3, by omega, by omega⟩]
          exact ⟨_, h6, .R hs (join_ok p (drain_ok vg (.cons v h)))⟩
        · cases e
      split at e
      · next h1 =>
        obtain ⟨h1, rfl⟩ := h1
        have := v_k (k := 0) vg h1
        subst this
        split at e
        case h_2 => cases e
        cases hs
        obtain ⟨f, -, h1, h2⟩ := R0_ok hn (.cons v h) e
        exact ⟨f, h1, h2⟩
      · cases e

theorem T_ok (hn : 2 ^ 27 ≤ n) {l r : List L} {xs ys : List Nat} (hl : EachN n l xs) (hr : EachN n r ys)
    (e : trT l r = some s) : ∃ f, nextT xs ys = some f ∧ Is n s f := by
  match l, xs, hl, r, ys, hr with
  | [], _, _, _, _, _ => cases e
  | [_], _, _, [], _, _ => cases e
  | _ :: _ :: _, _, _, [], _, _ => cases e
  | [_], [x], .cons v .nil, _ :: _, y :: _, .cons w r =>
    simp only [trT] at e
    simp only [nextT]
    split at e
    case isFalse => cases e
    next h1 =>
    cases e
    have := ge_ok hn (by omega) v h1
    rw [ite_eq_left this]
    exact ⟨_, rfl, .A (.cons (v_sub v 2 this) (.cons (v_up w 1) r))⟩
  | _ :: _ :: l, x :: x' :: _, .cons v (.cons v' h), _ :: _, y :: _, .cons w r =>
    simp only [trT] at e
    simp only [nextT]
    split at e
    · next h1 =>
      have := v_k (k := 1) v h1
      subst this
      rw [ite_eq_left rfl]
      split at e
      case isFalse => cases e
      next h1 =>
      have := ge_ok hn (by omega) v' h1
      rw [ite_eq_left this]
      split at e
      · cases e; cases h
        exact ⟨_, rfl, .A (.cons (v_sub v' 2 this) (.cons vc (.cons (v_up w 1) r)))⟩
      · cases e; cases h with
        | cons v h => exact ⟨_, rfl, .T (.cons v h) (.cons (v_sub v' 2 this) (.cons vc (.cons (v_up w 1) r)))⟩
    split at e
    · next h1 =>
      cases e
      have := ge_ok hn (by omega) v h1
      rw [ite_eq_right (by omega), ite_eq_left this]
      exact ⟨_, rfl, .T (.cons v' h) (.cons (v_sub v 2 this) (.cons (v_up w 1) r))⟩
    · cases e

theorem next_ok (hn : 2 ^ 27 ≤ n) {f : State} {s' : Sy} (hi : Is n s f) (e : trS s = some s') : ∃ f', next f = some f' ∧ Is n s' f' := by
  cases hi with
  | A h => exact A_ok hn h e
  | R h h' => exact R_ok hn h h' e
  | T h h' => exact T_ok hn h h' e
  | S h h' =>
    cases h with
    | nil => cases e
    | @cons p a g sg ys vg hs =>
      simp only [trS] at e
      split at e
      · next h1 =>
        obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by have := ge_ok hn (by omega) vg h1; omega⟩
        exact S1_ok hn p vg hs h' e
      split at e
      · next h1 =>
        obtain ⟨h1, rfl⟩ := h1
        have := v_k (k := 0) vg h1
        subst this
        split at e
        case h_2 => cases e
        split at e
        case isFalse => cases e
        next h1 =>
        cases hs with
        | @cons p' a' g' sg' ys' vg' hs' =>
        obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by have := ge_ok hn (by omega) vg' h1; omega⟩
        exact S2_ok hn _ vg' hs' h' e
      · cases e
  | B h h' =>
    cases h with
    | nil => cases e
    | @cons p a g sg ys vg hs =>
      simp only [trS] at e
      split at e
      · next h1 =>
        obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by have := ge_ok hn (by omega) vg h1; omega⟩
        exact B_ok hn p vg hs h' e
      · cases e
  | F h h' h'' =>
    cases h' with
    | nil => cases e
    | cons v h' =>
      cases h'' with
      | nil => cases e
      | cons w h'' =>
        cases h'' with
        | nil => cases e; exact ⟨_, rfl, .R h (.cons (v_add w v 1) h')⟩
        | cons w' h'' => cases e; exact ⟨_, rfl, .F h (.cons vc (.cons (v_add w v 1) h')) (.cons w' h'')⟩

theorem EachN.map {n' : Nat} {g : L → L} {k : L → Bool} (hg : ∀ l x, k l = true → V n l x → V n' (g l) x) {l : List L} {x : List Nat}
    (e : EachN n l x) (hk : l.all k = true) : EachN n' (l.map g) x := by
  induction e with
  | nil => exact .nil
  | cons v _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact .cons (hg _ _ hk.1 v) (ih hk.2)

/-- The machine comes from blank tape to the state. -/
def At (f : State) : Prop := ∃ t, steps t init = some (toF f).toCfg

theorem laws : Laws M Is fun f g => next f = some g where
  map_is := by
    intro n n' g k s f hg hi hk
    cases hi <;> simp only [M, Bool.and_eq_true] at hk
    · next h => exact .A (h.map hg hk)
    · next h h' => exact .S (h.map hg hk.1) (h'.map hg hk.2)
    · next h h' => exact .B (h.map hg hk.1) (h'.map hg hk.2)
    · next h h' h'' => exact .F (h.map hg hk.1.1) (h'.map hg hk.1.2) (h''.map hg hk.2)
    · next h h' => exact .R (h.map hg hk.1) (h'.map hg hk.2)
    · next h h' => exact .T (h.map hg hk.1) (h'.map hg hk.2)
  all_true s := by cases s <;> simp [M, allS]
  tr_ok hn hi ht := next_ok hn hi ht

theorem at_next (f g : State) (h : At f) (e : next f = some g) : At g := by
  obtain ⟨t, h⟩ := h
  have hl := step_rel f _ rfl
  rw [e] at hl
  obtain ⟨c, ⟨u, hu⟩, hr⟩ := hl
  exact ⟨t + (u + 1), by rw [← hr]; exact steps_seq trans h hu⟩

/-! ## The start and the end -/

/-- The state with its numbers. -/
def val (n : Nat) (l : L) : Nat := (l.m * n + l.b : Int).toNat

def conc (n : Nat) : Sy → State
  | .A bl => .A (bl.map (val n))
  | .S segs rest => .S (segs.map fun p => (p.1, val n p.2)) (rest.map (val n))
  | .B segs rest => .B (segs.map fun p => (p.1, val n p.2)) (rest.map (val n))
  | .F segs T rest => .F (segs.map fun p => (p.1, val n p.2)) (T.map (val n)) (rest.map (val n))
  | .R segs Rb => .R (segs.map fun p => (p.1, val n p.2)) (Rb.map (val n))
  | .T Lb Rr => .T (Lb.map (val n)) (Rr.map (val n))

theorem val_ok (v : V n a x) : val n a = x := by unfold V at v; unfold val; omega

theorem mapN_ok {l : List L} {xs : List Nat} (h : EachN n l xs) : l.map (val n) = xs := by
  induction h with
  | nil => rfl
  | cons v _ ih => rw [List.map_cons, ih, val_ok v]

theorem mapS_ok {l : SideL} {xs : CommonWalk.Side} (h : Each n l xs) : (l.map fun p => (p.1, val n p.2)) = xs := by
  induction h with
  | nil => rfl
  | cons v _ ih => rw [List.map_cons, ih, val_ok v]

theorem conc_ok {f : State} (h : Is n s f) : conc n s = f := by
  cases h <;> simp only [conc]
  · next h => rw [mapN_ok h]
  · next h h' => rw [mapS_ok h, mapN_ok h']
  · next h h' => rw [mapS_ok h, mapN_ok h']
  · next h h' h'' => rw [mapS_ok h, mapN_ok h', mapN_ok h'']
  · next h h' => rw [mapS_ok h, mapN_ok h']
  · next h h' => rw [mapN_ok h, mapN_ok h']

theorem symbN (N : Nat) : ∀ l : List Nat, EachN N (l.map (symb N)) l
  | [] => .nil
  | x :: l => .cons (symb_v N x) (symbN N l)

/-- `m` steps one by one to a round start, then jumps from its largest block until the unread number has more than `B` binary digits; at most
100 steps later the tape is wider than `10^e`. -/
def far (e B m f : Nat) : Bool := match itr m (.A [7]) with
  | some (.A bl) => match FallWalk.run (walk M) B f (.go (.A (bl.map (symb (bl.foldl Nat.max 0))))) (bl.foldl Nat.max 0) with
    | none => false
    | some (s, n) => findA 100 (conc n s.st) (10 ^ e)
  | _ => false

/-- **Bounded run.** If `far e B m f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B m f : Nat} (h : far e B m f = true) : ∀ t, t ≤ 10 ^ e → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next bl h0 =>
  split at h
  · cases h
  next s n hw =>
  obtain ⟨t₀, c₀, h1, h2⟩ := reach m _ _ h0 _ rfl
  have h3 : At (.A bl) := ⟨120 + t₀, by rw [← h2]; exact steps_seq trans blank_A7 h1⟩
  obtain ⟨⟨f', hi, t, ht⟩, -⟩ := FallWalk.run_sound mul_pos (rule laws (A := At) at_next) B f _ _ _ _ hw ⟨.A bl, .A (symbN _ bl), h3⟩
  rw [conc_ok hi] at h
  obtain ⟨j, bl', hj, hl, hB⟩ := findA_sound 100 _ _ h
  obtain ⟨u, c', hu, hr⟩ := reach j _ _ hj _ rfl
  have h4 := steps_seq trans ht hu
  have hc := A_last bl' hl
  rw [← hr] at hc
  exact TM.PowSieve.runs_to fun _ => ⟨t + u, c', Nat.le_trans hB (TM.PowSieve.time_ge h4 (.inr hc)), h4⟩

end H4905.Walk

#print axioms H4905.Walk.far_sound
