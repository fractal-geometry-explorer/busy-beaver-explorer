import FastMap
import TM.PowSieve
import TM.FallWalk

/-!
# 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB: the block map as a walk on one number

In a run of rounds with one large block `1^n` every block of the following lists is `m n' + b`, where `n'` are the binary digits of `n` not
yet read.  So the lists can be kept as lists of pairs `(m, b)` in the state of a walk on the one number `n'` (`TM/FallWalk.lean`),
and many moves are made at once.  `tr` is `fnext` of `FastMap.lean` on such lists: it needs the last two digits of one block, or that a block
is large.  When only one block depends on `n'` any more, that block is the new number.
-/

set_option autoImplicit false

namespace H96840.Walk

open TM TM.MixedWalk TM.FallWalk

/-- The number `m n + b`, for the unread `n`. -/
structure L where
  m : Nat
  b : Int
  deriving DecidableEq

def cst (b : Int) : L := ⟨0, b⟩

inductive Sy where
  | a (l r : List L)
  | c (l r : List L)
  | e (l r : List L)
  | f (l r : List L)

def h : List L → L
  | [] => ⟨0, 0⟩
  | x :: _ => x

/-- At least 7 for every `n ≥ 2^27`. -/
def big (l : L) : Bool := l.m != 0 && decide (-2 ^ 26 ≤ l.b)

def add (x y : L) (b : Int) : L := ⟨x.m + y.m, x.b + y.b + b⟩

def landS (v : L) (l r : List L) : Sy := if v.b % 2 = 0 then .a l r else .c l r

/-- `fnext` on pairs; `none` where digits are missing (or the machine halts). -/
def tr : Sy → Option Sy
  | .a l r =>
    let x := h r
    let r' := r.tail
    if x = cst 0 then
      if (h l).m % 4 = 0 then some (landS (h l) l.tail (add (h l) (h r') 2 :: r'.tail)) else none
    else if (x.m = 0 ∧ 2 ≤ x.b) ∨ big x then
      if h r' = cst 0 then
        match l with
        | [] =>
          if x.m % 4 = 0 then
            if x.b % 2 = 0 then some (.a [] (cst 0 :: cst 0 :: ⟨(h r'.tail).m + 3 * (x.m / 2), (h r'.tail).b + 3 * (x.b / 2)⟩ :: r'.tail.tail))
            else some (.c [⟨x.m, x.b - 1⟩] (⟨(h r'.tail).m, (h r'.tail).b + 3⟩ :: r'.tail.tail))
          else none
        | y :: l => some (.c (add y x (-1) :: l) (⟨(h r'.tail).m, (h r'.tail).b + 3⟩ :: r'.tail.tail))
      else if (h r').m = 0 ∨ big (h r') then some (.a (cst 1 :: add (h l) x (-1) :: l.tail) (h r' :: r'.tail))
      else none
    else none
  | .c l r =>
    let x := h l
    if x = cst 0 then some (.e l.tail (cst 0 :: r))
    else if x.m = 0 ∨ big x then
      if x.m % 4 = 0 then some (landS ⟨x.m, x.b - 1⟩ l.tail (⟨x.m, x.b - 1⟩ :: cst 0 :: r)) else none
    else none
  | .e l r =>
    let l' : List L := ⟨(h l).m, (h l).b + 1⟩ :: l.tail
    match r with
    | [] => some (.f l' [])
    | z :: r =>
      if z = cst 0 then
        let y := h r
        if h r.tail = cst 0 then
          if y.m % 4 = 0 then
            if y.b % 2 = 1 ∧ ((y.m = 0 ∧ 5 ≤ y.b) ∨ big y) then
              let q := (y.b - 1) / 4
              some (.e (⟨(h l).m + y.m / 4, (h l).b + q⟩ :: l.tail)
                (cst 0 :: cst (y.b - 4 * q) :: cst 0 :: ⟨(h r.tail.tail).m + 3 * (y.m / 4), (h r.tail.tail).b + 3 * q⟩ :: r.tail.tail.tail))
            else if y.m = 0 ∨ y.b % 2 = 0 then some (.f l' (z :: r))
            else none
          else none
        else if (h r.tail).m = 0 ∨ big (h r.tail) then some (.f l' (z :: r))
        else none
      else none
  | .f l r =>
    let x := h r
    if x = cst 0 then some (.f (cst 0 :: l) r.tail)
    else if x = cst 1 then some (.c l (⟨(h r.tail).m, (h r.tail).b + 1⟩ :: r.tail.tail))
    else if x = cst 3 then some (.a (cst 1 :: cst 0 :: l) r.tail)
    else if (x.m = 0 ∧ 4 ≤ x.b) ∨ big x then some (.a (cst 0 :: l) (⟨x.m, x.b - 2⟩ :: r.tail))
    else none

/-- `x` is `m n + b`. -/
def V (n : Nat) (l : L) (x : Nat) : Prop := (x : Int) = l.m * n + l.b

/-- Entry by entry. -/
inductive Each (n : Nat) : List L → List Nat → Prop
  | nil : Each n [] []
  | cons {l : L} {x : Nat} {ls : List L} {xs : List Nat} : V n l x → Each n ls xs → Each n (l :: ls) (x :: xs)

inductive Is (n : Nat) : Sy → Fr → Prop
  | a {l r : List L} {x y : List Nat} : Each n l x → Each n r y → Is n (.a l r) (.a x y)
  | c {l r : List L} {x y : List Nat} : Each n l x → Each n r y → Is n (.c l r) (.c x y)
  | e {l r : List L} {x y : List Nat} : Each n l x → Each n r y → Is n (.e l r) (.e x y)
  | f {l r : List L} {x y : List Nat} : Each n l x → Each n r y → Is n (.f l r) (.f x y)

theorem v_h {n : Nat} {l : List L} {x : List Nat} (e : Each n l x) : V n (h l) (hd x) := by
  cases e with
  | nil => simp [V, h, hd]
  | cons e _ => exact e

theorem Each.tl {n : Nat} {l : List L} {x : List Nat} (e : Each n l x) : Each n l.tail x.tail := by
  cases e with
  | nil => exact .nil
  | cons _ e => exact e

theorem v_cst {n x : Nat} {b : Int} : V n (cst b) x ↔ (x : Int) = b := by simp [V, cst]

theorem v_zero {n x : Nat} {l : L} (v : V n l x) (e : l = cst 0) : x = 0 := by
  subst e; have := v_cst.mp v; omega

theorem v_m0 {n x : Nat} {l : L} (v : V n l x) (e : l.m = 0) : (x : Int) = l.b := by
  unfold V at v; rw [v, e]; simp

theorem big_ge {n x : Nat} {l : L} (hn : 2 ^ 27 ≤ n) (v : V n l x) (hb : big l = true) : 7 ≤ x := by
  simp only [big, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
  obtain ⟨h1, h2⟩ := hb
  unfold V at v
  have : n ≤ l.m * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
  have : (n : Int) ≤ l.m * n := by exact_mod_cast this
  omega

/-- With `4 ∣ m`, `x = 4 (m/4) n + b`. -/
theorem v_four {n x : Nat} {l : L} (v : V n l x) (hm : l.m % 4 = 0) : (x : Int) = 4 * ((l.m / 4 : Nat) * (n : Int)) + l.b := by
  unfold V at v
  have : l.m = 4 * (l.m / 4) := by omega
  rw [v]
  generalize l.m / 4 = k at *
  rw [this]; push_cast; grind

theorem v_nz {n x : Nat} {l : L} (v : V n l x) (hn : 2 ^ 27 ≤ n) (h0 : l ≠ cst 0) (h1 : l.m = 0 ∨ big l = true) : 0 < x := by
  rcases h1 with h1 | h1
  · have := v_m0 v h1
    have : l.b ≠ 0 := by intro hb; exact h0 (by cases l; simp_all [cst])
    omega
  · have := big_ge hn v h1; omega

theorem land_is {n v : Nat} {w : L} {l r : List L} {x y : List Nat} (hv : ((v : Int) - w.b) % 2 = 0) (hl : Each n l x) (hr : Each n r y) :
    Is n (landS w l r) (land v x y) := by
  unfold landS land
  by_cases h0 : v % 2 = 0
  · rw [ite_eq_left h0, ite_eq_left (by omega)]; exact .a hl hr
  · rw [ite_eq_right h0, ite_eq_right (by omega)]; exact .c hl hr

/-- What a pass needs: a run of the machine to a frame behind the new pairs. -/
def Ok (n : Nat) (f : Fr) (s : Sy) : Prop := ∃ g k, fnext f = some (g, k) ∧ Is n s g

theorem fnext_f (L R : List Nat) : fnext (.f L R) = (next (.f L R)).map fun g => (g, 1) := rfl
theorem fnext_c (L R : List Nat) : fnext (.c L R) = (next (.c L R)).map fun g => (g, 1) := rfl

theorem fnext_a (L R : List Nat) (hc : ¬ (L = [] ∧ hd R % 2 = 0 ∧ 2 ≤ hd R ∧ hd R.tail = 0)) :
    fnext (.a L R) = (next (.a L R)).map fun g => (g, 1) := by
  cases L with
  | nil => unfold fnext; simp only; rw [ite_eq_right (fun h => hc ⟨rfl, h⟩)]
  | cons => rfl

theorem tr_ok {n : Nat} (hn : 2 ^ 27 ≤ n) {s s' : Sy} {g : Fr} (hi : Is n s g) (ht : tr s = some s') : Ok n g s' := by
  cases hi with
  | @f l r x y hl hr =>
    have hx := v_h hr
    simp only [tr] at ht
    split at ht
    · next h0 =>
      cases ht
      have := v_zero hx h0
      exact ⟨_, _, by rw [fnext_f]; simp only [next]; rw [this]; rfl, .f (.cons (v_cst.mpr rfl) hl) hr.tl⟩
    split at ht
    · next h0 =>
      cases ht
      rw [h0] at hx
      have : hd y = 1 := by have := v_cst.mp hx; omega
      refine ⟨_, _, by rw [fnext_f]; simp only [next]; rw [this]; rfl, .c hl (.cons ?_ hr.tl.tl)⟩
      have := v_h hr.tl; unfold V at this ⊢; push_cast; omega
    split at ht
    · next h0 =>
      cases ht
      rw [h0] at hx
      have : hd y = 3 := by have := v_cst.mp hx; omega
      exact ⟨_, _, by rw [fnext_f]; simp only [next]; rw [this]; rfl, .a (.cons (v_cst.mpr rfl) (.cons (v_cst.mpr rfl) hl)) hr.tl⟩
    split at ht
    · next h0 =>
      cases ht
      have : 4 ≤ hd y := by
        rcases h0 with h0 | h0
        · have := v_m0 hx h0.1; omega
        · have := big_ge hn hx h0; omega
      obtain ⟨k, hk⟩ : ∃ k, hd y = k + 4 := ⟨hd y - 4, by omega⟩
      refine ⟨_, _, by rw [fnext_f]; simp only [next]; rw [hk]; rfl, .a (.cons (v_cst.mpr rfl) hl) (.cons ?_ hr.tl)⟩
      rw [hk] at hx; unfold V at hx ⊢; push_cast at hx ⊢; omega
    · cases ht
  | @c l r x y hl hr =>
    have hx := v_h hl
    simp only [tr] at ht
    split at ht
    · next h0 =>
      cases ht
      have := v_zero hx h0
      exact ⟨_, _, by rw [fnext_c]; simp only [next]; rw [this]; rfl, .e hl.tl (.cons (v_cst.mpr rfl) hr)⟩
    split at ht
    · next h0 h1 =>
      split at ht
      · next h4 =>
        cases ht
        have hp := v_nz hx hn h0 h1
        have h5 := v_four hx h4
        obtain ⟨k, hk⟩ : ∃ k, hd x = k + 1 := ⟨hd x - 1, by omega⟩
        refine ⟨_, _, by rw [fnext_c]; simp only [next]; rw [hk]; rfl, land_is ?_ hl.tl (.cons ?_ (.cons (v_cst.mpr rfl) hr))⟩
        · rw [hk] at h5; push_cast at h5; simp only; omega
        · rw [hk] at hx; unfold V at hx ⊢; push_cast at hx ⊢; omega
      · cases ht
    · cases ht
  | @e l r x y hl hr =>
    have hx := v_h hl
    have hl' : Each n (⟨(h l).m, (h l).b + 1⟩ :: l.tail) ((hd x + 1) :: x.tail) :=
      .cons (by unfold V at hx ⊢; push_cast; omega) hl.tl
    simp only [tr] at ht
    cases hr with
    | nil =>
      cases ht
      exact ⟨_, _, rfl, .f hl' .nil⟩
    | @cons z z' r y hz hr =>
      simp only at ht
      split at ht
      case isFalse => cases ht
      next h0 =>
      have hz' := v_zero hz h0
      subst hz'
      have hy := v_h hr
      have hy2 := v_h hr.tl
      have hy3 := v_h hr.tl.tl
      have go (hc : ¬ (hd y % 2 = 1 ∧ 5 ≤ hd y ∧ hd y.tail = 0)) : Ok n (.e x (0 :: y)) (.f (⟨(h l).m, (h l).b + 1⟩ :: l.tail) (z :: r)) :=
        ⟨_, _, by unfold fnext; simp only; rw [ite_eq_right hc], .f hl' (.cons hz hr)⟩
      split at ht
      · next h1 =>
        have h1' := v_zero hy2 h1
        split at ht
        case isFalse => cases ht
        next h4 =>
        have h5 := v_four hy h4
        split at ht
        · next h2 =>
          cases ht
          have h6 : 5 ≤ hd y := by
            rcases h2.2 with h3 | h3
            · have := v_m0 hy h3.1; omega
            · have := big_ge hn hy h3; omega
          refine ⟨_, _, by unfold fnext; simp only; rw [ite_eq_left ⟨by omega, h6, h1'⟩],
            .e (.cons ?_ hl.tl) (.cons (v_cst.mpr rfl) (.cons (v_cst.mpr ?_) (.cons (v_cst.mpr rfl) (.cons ?_ hr.tl.tl.tl))))⟩
          · unfold V at hx ⊢; simp only; generalize (h r).m / 4 = k at h5 ⊢; push_cast; simp only [Int.add_mul]; omega
          · omega
          · unfold V at hy3 ⊢; simp only; generalize (h r).m / 4 = k at h5 ⊢; push_cast; simp only [Int.add_mul, Int.mul_assoc]; omega
        split at ht
        · next h2 h3 =>
          cases ht
          refine go ?_
          rintro ⟨h6, h7, -⟩
          rcases h3 with h3 | h3
          · exact h2 ⟨by omega, Or.inl ⟨h3, by have := v_m0 hy h3; omega⟩⟩
          · omega
        · cases ht
      split at ht
      · next h1 h2 =>
        cases ht
        have := v_nz hy2 hn h1 h2
        exact go (fun hc => by omega)
      · cases ht
  | @a l r x y hl hr =>
    have hx := v_h hr
    have hl1 := v_h hl
    have hy2 := v_h hr.tl
    have hy3 := v_h hr.tl.tl
    simp only [tr] at ht
    split at ht
    · next h0 =>
      have h0' := v_zero hx h0
      split at ht
      · next h4 =>
        cases ht
        have h5 := v_four hl1 h4
        refine ⟨_, _, by rw [fnext_a _ _ (fun hc => by omega)]; simp only [next]; rw [h0']; rfl, land_is ?_ hl.tl (.cons ?_ hr.tl.tl)⟩
        · omega
        · unfold V add at *; push_cast; simp only [Int.add_mul]; omega
      · cases ht
    split at ht
    case isFalse => cases ht
    next h0 h1 =>
    have h2 : 2 ≤ hd y := by
      rcases h1 with h1 | h1
      · have := v_m0 hx h1.1; omega
      · have := big_ge hn hx h1; omega
    obtain ⟨k, hk⟩ : ∃ k, hd y = k + 2 := ⟨hd y - 2, by omega⟩
    split at ht
    · next h3 =>
      have h3' := v_zero hy2 h3
      cases hl with
      | nil =>
        simp only at ht
        split at ht
        case isFalse => cases ht
        next h4 =>
        have h5 := v_four hx h4
        split at ht
        · next h6 =>
          cases ht
          refine ⟨_, _, by unfold fnext; simp only; rw [ite_eq_left ⟨by omega, h2, h3'⟩],
            .a .nil (.cons (v_cst.mpr rfl) (.cons (v_cst.mpr rfl) (.cons ?_ hr.tl.tl.tl)))⟩
          have h7 : (h r).m / 2 = 2 * ((h r).m / 4) := by omega
          unfold V at hy3 ⊢; simp only; rw [h7]; generalize (h r).m / 4 = k at h5 ⊢; push_cast; simp only [Int.add_mul, Int.mul_assoc]; omega
        · cases ht
          refine ⟨_, _, by rw [fnext_a _ _ (fun hc => by omega)]; simp only [next]; rw [hk]; simp only [nextA]; rw [h3']; rfl,
            .c (.cons ?_ .nil) (.cons ?_ hr.tl.tl.tl)⟩
          · rw [hk] at hx; unfold V at hx ⊢; simp only [hd]; push_cast at hx ⊢; omega
          · unfold V at hy3 ⊢; push_cast; omega
      | @cons w w' l x hw hl =>
        cases ht
        refine ⟨_, _, by rw [fnext_a _ _ (fun hc => by simp at hc)]; simp only [next]; rw [hk]; simp only [nextA]; rw [h3']; rfl,
          .c (.cons ?_ hl) (.cons ?_ hr.tl.tl.tl)⟩
        · rw [hk] at hx; unfold V add at *; simp only [hd]; push_cast at hx ⊢; simp only [Int.add_mul]; omega
        · unfold V at hy3 ⊢; push_cast; omega
    split at ht
    · next h3 h4 =>
      cases ht
      have h5 := v_nz hy2 hn h3 h4
      obtain ⟨j, hj⟩ : ∃ j, hd y.tail = j + 1 := ⟨hd y.tail - 1, by omega⟩
      refine ⟨_, _, by rw [fnext_a _ _ (fun hc => by omega)]; simp only [next]; rw [hk]; simp only [nextA]; rw [hj]; rfl,
        .a (.cons (v_cst.mpr rfl) (.cons ?_ hl.tl)) (.cons ?_ hr.tl.tl)⟩
      · rw [hk] at hx; unfold V add at *; push_cast at hx ⊢; simp only [Int.add_mul]; omega
      · rw [← hj]; exact hy2
    · cases ht

/-! ## The walk -/

/-- `tr` as long as it can. -/
def goes : Nat → Sy → Sy
  | 0, s => s
  | f + 1, s => match tr s with
    | none => s
    | some s' => goes f s'

/-- The same on every entry. -/
def Sy.map (g : L → L) : Sy → Sy
  | .a l r => .a (l.map g) (r.map g)
  | .c l r => .c (l.map g) (r.map g)
  | .e l r => .e (l.map g) (r.map g)
  | .f l r => .f (l.map g) (r.map g)

def Sy.all (g : L → Bool) : Sy → Bool
  | .a l r | .c l r | .e l r | .f l r => l.all g && r.all g

/-- The smallest `m > 0`, with its `b`. -/
def least (w : L) (l : List L) : L := l.foldl (fun w x => if x.m != 0 && (w.m == 0 || x.m < w.m) then x else w) w

def Sy.least : Sy → L
  | .a l r | .c l r | .e l r | .f l r => Walk.least (Walk.least (cst 0) l) r

/-- `go s`: read two digits.  `new w s`: every `m` is a multiple of that of `w`, so go on with the number `w`. -/
inductive Sym where
  | go (s : Sy)
  | new (w : L) (s : Sy)

def pack (s : Sy) : Sym :=
  let w := s.least
  if 1 < w.m && decide (-2 ^ 26 ≤ w.b) && s.all (fun x => x.m % w.m == 0) then .new w s else .go s

/-- Two digits read. -/
def rd (r : Nat) (l : L) : L := ⟨4 * l.m, l.m * r + l.b⟩

/-- `k (w.m n + w.b) + b'`. -/
def over (w l : L) : L := let k := l.m / w.m; ⟨k, l.b - k * w.b⟩

def nxt (s : Sym) (r : Nat) : Option (Sym × Int) :=
  match s with
  | .go s => some (pack (goes 1000 (s.map (rd r))), 0)
  | .new w s => if 0 < w.m ∧ -2 ^ 26 ≤ w.b ∧ s.all (fun x => x.m % w.m == 0) = true then some (.go (s.map (over w)), w.b) else none

def W : Walk Sym where
  bits s := match s with
    | .go _ => 2
    | .new .. => 0
  mul s := match s with
    | .go _ => 1
    | .new w _ => if w.m = 0 then 1 else w.m
  nxt := nxt
  need _ := 2 ^ 30

/-- The largest block of a frame. -/
def top (l : List Nat) (w : Nat) : Nat := l.foldl Nat.max w

def symb (N x : Nat) : L := if x = N then ⟨1, 0⟩ else cst x

/-- The largest block is the number. -/
def lift : Fr → Sy × Nat
  | .a l r => let N := top l (top r 0); (.a (l.map (symb N)) (r.map (symb N)), N)
  | .c l r => let N := top l (top r 0); (.c (l.map (symb N)) (r.map (symb N)), N)
  | .e l r => let N := top l (top r 0); (.e (l.map (symb N)) (r.map (symb N)), N)
  | .f l r => let N := top l (top r 0); (.f (l.map (symb N)) (r.map (symb N)), N)

/-! ## The walk follows the machine -/

theorem Each.map {n n' : Nat} {g : L → L} {k : L → Bool} (hg : ∀ l x, k l = true → V n l x → V n' (g l) x) {l : List L} {x : List Nat}
    (e : Each n l x) (hk : l.all k = true) : Each n' (l.map g) x := by
  induction e with
  | nil => exact .nil
  | cons v _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact .cons (hg _ _ hk.1 v) (ih hk.2)

theorem Is.map {n n' : Nat} {g : L → L} {k : L → Bool} (hg : ∀ l x, k l = true → V n l x → V n' (g l) x) {s : Sy} {f : Fr}
    (e : Is n s f) (hk : s.all k = true) : Is n' (s.map g) f := by
  cases e <;> simp only [Sy.all, Bool.and_eq_true] at hk <;> rename_i h1 h2
  · exact .a (h1.map hg hk.1) (h2.map hg hk.2)
  · exact .c (h1.map hg hk.1) (h2.map hg hk.2)
  · exact .e (h1.map hg hk.1) (h2.map hg hk.2)
  · exact .f (h1.map hg hk.1) (h2.map hg hk.2)

theorem all_true (s : Sy) : s.all (fun _ => true) = true := by
  cases s <;> simp [Sy.all]

def Sym.sy : Sym → Sy
  | .go s => s
  | .new _ s => s

theorem pack_sy (s : Sy) : (pack s).sy = s := by unfold pack; simp only; split <;> rfl

/-- The machine comes from blank tape to a frame behind `s`. -/
def P (s : Sym) (n : Nat) : Prop := ∃ f t, Is n s.sy f ∧ steps t init = some f.cfg

theorem goes_ok {n : Nat} (hn : 2 ^ 27 ≤ n) : ∀ (k : Nat) (s : Sy) (f : Fr) (t : Nat), Is n s f → steps t init = some f.cfg →
    ∃ f' t', Is n (goes k s) f' ∧ steps t' init = some f'.cfg := by
  intro k
  induction k with
  | zero => intro s f t h e; exact ⟨f, t, h, e⟩
  | succ k ih =>
    intro s f t h e
    unfold goes
    split
    · exact ⟨f, t, h, e⟩
    · next s' hs =>
      obtain ⟨g, k', h1, h2⟩ := tr_ok hn h hs
      obtain ⟨m, -, h3⟩ := fnext_sound h1
      exact ih s' g _ h2 (steps_seq trans e h3)

theorem rule : FallWalk.Rule W P := by
  intro s q r s' a hr hn hx hP
  obtain ⟨f, t, hi, ht⟩ := hP
  cases s with
  | go s =>
    simp only [W] at hr hn hi ⊢
    simp only [W, nxt] at hx
    cases hx
    have h1 : Is q (s.map (rd r)) f := hi.map (k := fun _ => true) (fun l x _ v => by
      unfold V rd at *; rw [v]; push_cast; grind) (all_true s)
    obtain ⟨f', t', h2, h3⟩ := goes_ok (n := q) (by omega) 1000 _ f t h1 ht
    exact ⟨q, ⟨f', t', by rw [pack_sy]; exact h2, h3⟩, by simp⟩
  | new w s =>
    simp only [W] at hr hn hi ⊢
    simp only [W, nxt] at hx
    split at hx
    case isFalse => cases hx
    next hc =>
    cases hx
    obtain ⟨h1, h2, h3⟩ := hc
    have hr' : r = 0 := by simpa using hr
    subst hr'
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hn hi
    rw [ite_eq_right (by omega)]
    have h4 : (q : Int) ≤ w.m * q := by exact_mod_cast Nat.le_mul_of_pos_left q h1
    obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (w.m : Int) * q + w.b by omega)
    refine ⟨n', ⟨f, t, ?_, ht⟩, hn'.symm⟩
    refine hi.map (k := fun x => x.m % w.m == 0) (fun l x hk v => ?_) h3
    have hd : l.m = w.m * (l.m / w.m) := by
      have := Nat.div_add_mod l.m w.m
      have : l.m % w.m = 0 := by simpa using hk
      omega
    unfold V over at *
    simp only
    generalize l.m / w.m = k at *
    rw [← hn', v, hd]; push_cast; grind

theorem mul_pos (s : Sym) : 0 < W.mul s := by
  cases s <;> simp only [W]
  · decide
  · split <;> omega

/-! ## The start and the end -/

theorem symb_v (N x : Nat) : V N (symb N x) x := by
  unfold symb; split
  · next h => subst h; simp [V]
  · simp [V, cst]

theorem symb_all (N : Nat) : ∀ l : List Nat, Each N (l.map (symb N)) l
  | [] => .nil
  | x :: l => .cons (symb_v N x) (symb_all N l)

theorem lift_is (f : Fr) : Is (lift f).2 (lift f).1 f := by
  cases f
  · exact .a (symb_all _ _) (symb_all _ _)
  · exact .c (symb_all _ _) (symb_all _ _)
  · exact .e (symb_all _ _) (symb_all _ _)
  · exact .f (symb_all _ _) (symb_all _ _)

def fsteps : Nat → Fr → Option Fr
  | 0, f => some f
  | k + 1, f => match fnext f with
    | none => none
    | some (g, _) => fsteps k g

theorem fsteps_ok : ∀ (k : Nat) (f g : Fr) (t : Nat), steps t init = some f.cfg → fsteps k f = some g → ∃ t', steps t' init = some g.cfg := by
  intro k
  induction k with
  | zero => intro f g t h e; cases e; exact ⟨t, h⟩
  | succ k ih =>
    intro f g t h e
    unfold fsteps at e
    split at e
    · cases e
    · next h1 =>
      obtain ⟨m, -, h2⟩ := fnext_sound h1
      exact ih _ g _ (steps_seq trans h h2) e

theorem rep_in : ∀ (a : Nat) (X : Tape) (i : Nat), i < a → rep a [true] X i = true
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => rfl
  | a + 1, X, i + 1, h => rep_in a X i (by omega)

theorem rep_out : ∀ (a : Nat) (X : Tape) (j : Nat), rep a [true] X (a + j) = X j
  | 0, X, j => by rw [Nat.zero_add]; rfl
  | a + 1, X, j => by rw [show a + 1 + j = (a + j) + 1 by omega]; exact rep_out a X j

/-- A block of `x ≥ 1` cells has a 1 at distance `x - 1` or more. -/
theorem blk_far : ∀ (l : List Nat) (x : Nat), x ∈ l → 0 < x → ∃ i, x ≤ i + 1 ∧ blk l i = true
  | a :: l, x, h, h0 => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ⟨x - 1, by omega, rep_in x _ _ (by omega)⟩
    · obtain ⟨i, h1, h2⟩ := blk_far l x h h0
      refine ⟨a + (i + 1), by omega, ?_⟩
      show rep a [true] (cons false (blk l)) (a + (i + 1)) = true
      rw [rep_out]; exact h2

/-- Some number of the state is above `T`. -/
def Sy.above (T n : Nat) : Sy → Bool
  | .a l r | .c l r | .e l r | .f l r => (l ++ r).any fun x => decide ((T : Int) < x.m * n + x.b)

theorem Each.mem {n : Nat} {l : List L} {x : List Nat} (e : Each n l x) {w : L} (hw : w ∈ l) : ∃ y ∈ x, V n w y := by
  induction e with
  | nil => cases hw
  | cons v _ ih =>
    rcases List.mem_cons.mp hw with h | h
    · subst h; exact ⟨_, List.mem_cons_self, v⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

theorem far_side {n T : Nat} {l r : List L} {x y : List Nat} (h1 : Each n l x) (h2 : Each n r y)
    (h : ((l ++ r).any fun x => decide ((T : Int) < x.m * n + x.b)) = true) :
    ∃ i, T ≤ i ∧ (blk x i = true ∨ blk y i = true) := by
  obtain ⟨w, hw, h3⟩ := List.any_eq_true.mp h
  have h3 := of_decide_eq_true h3
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨z, hz, v⟩ := h1.mem hw
    unfold V at v
    obtain ⟨i, h4, h5⟩ := blk_far x z hz (by omega)
    exact ⟨i, by omega, .inl h5⟩
  · obtain ⟨z, hz, v⟩ := h2.mem hw
    unfold V at v
    obtain ⟨i, h4, h5⟩ := blk_far y z hz (by omega)
    exact ⟨i, by omega, .inr h5⟩

theorem above_time {n T t : Nat} {s : Sy} {f : Fr} (hi : Is n s f) (h : s.above T n = true) (ht : steps t init = some f.cfg) : T ≤ t := by
  cases hi <;> rename_i h1 h2 <;> obtain ⟨i, h3, h4⟩ := far_side h1 h2 h
  · rcases h4 with h4 | h4
    · exact Nat.le_trans h3 (TM.PowSieve.time_ge ht (.inl h4))
    · exact Nat.le_trans h3 (Nat.le_of_succ_le (TM.PowSieve.time_ge ht (i := i + 1) (.inr h4)))
  · rcases h4 with h4 | h4
    · exact Nat.le_trans h3 (TM.PowSieve.time_ge ht (.inl h4))
    · exact Nat.le_trans h3 (Nat.le_of_succ_le (TM.PowSieve.time_ge ht (i := i + 1) (.inr h4)))
  · rcases h4 with h4 | h4
    · exact Nat.le_trans h3 (TM.PowSieve.time_ge ht (.inl h4))
    · exact Nat.le_trans h3 (Nat.le_of_succ_le (TM.PowSieve.time_ge ht (i := i + 1) (.inr h4)))
  · rcases h4 with h4 | h4
    · exact Nat.le_trans h3 (TM.PowSieve.time_ge ht (.inl h4))
    · exact Nat.le_trans h3 (TM.PowSieve.time_ge ht (.inr h4))

/-- `m` moves one by one, then jumps until the unread number has more than `B` binary digits; some block is then longer than `10^e`. -/
def far (e B m f : Nat) : Bool := match fsteps m (.a [] []) with
  | none => false
  | some g => match FallWalk.run W B f (.go (lift g).1) (lift g).2 with
    | none => false
    | some (s, n) => s.sy.above (10 ^ e) n

/-- **Bounded run.** If `far e B m f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B m f : Nat} (h : far e B m f = true) : ∀ t, t ≤ 10 ^ e → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  · cases h
  next g h0 =>
  split at h
  · cases h
  next s n hw =>
  obtain ⟨t₀, h1⟩ := fsteps_ok m _ g 0 (by rw [init_cfg]; rfl) h0
  obtain ⟨⟨f', t, hi, ht⟩, -⟩ := FallWalk.run_sound mul_pos rule B f _ _ _ _ hw ⟨g, t₀, lift_is g, h1⟩
  exact TM.PowSieve.runs_to fun _ => ⟨t, _, above_time hi h ht, ht⟩

end H96840.Walk

#print axioms H96840.Walk.far_sound
