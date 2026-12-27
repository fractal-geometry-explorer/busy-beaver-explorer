import Endings

/-!
# Endings with case splits

The calculation of `Endings.lean` once more, now with sizes that are sums over any number of variables (`Lin`).  When a move
depends on a size, `stp` says which question to ask (`Sp`: is a variable 0, its remainder, which of two variables is larger), and
`tree` goes on in every case.  So one evaluation proves the next visit of the left end for all sizes at once (`tree_sound`).
-/

namespace H39050.Cases

open TM Lists Fast Phases
open Endings (Far far_lev Step Far.step Step.low Step.words loop_go words_go swap5 w_app comm_rep one_gos back_low)

/-! ## Linear sizes -/

abbrev Env := Nat → Nat

/-- The coefficients of the variables 0, 1, 2, … -/
abbrev Lin := List Nat

def dot (v : Env) : Nat → Lin → Nat
  | _, [] => 0
  | i, a :: s => a * v i + dot v (i + 1) s

def val (v : Env) (t : Lin) : Nat := dot v 0 t

def add : Lin → Lin → Lin
  | [], t => t
  | s, [] => s
  | a :: s, b :: t => (a + b) :: add s t

def mul (m : Nat) (t : Lin) : Lin := t.map (m * ·)

def isZ (t : Lin) : Bool := t.all (· == 0)

def le : Lin → Lin → Bool
  | [], _ => true
  | a :: s, [] => a == 0 && le s []
  | a :: s, b :: t => Nat.ble a b && le s t

/-- `t - s`. -/
def sub : Lin → Lin → Lin
  | t, [] => t
  | [], _ => []
  | b :: t, a :: s => (b - a) :: sub t s

def low2 : Lin → Lin → Lin
  | a :: s, b :: t => Nat.min a b :: low2 s t
  | _, _ => []

/-- The variable x alone. -/
def var : Nat → Lin
  | 0 => [1]
  | x + 1 => 0 :: var x

section
variable (v : Env)

theorem dot_add : ∀ (s t : Lin) (i : Nat), dot v i (add s t) = dot v i s + dot v i t
  | [], t, i => by simp only [add, dot, Nat.zero_add]
  | _ :: _, [], i => by simp only [add, dot, Nat.add_zero]
  | a :: s, b :: t, i => by simp only [add, dot, dot_add s t, Nat.add_mul]; omega

theorem dot_mul (m : Nat) : ∀ (t : Lin) (i : Nat), dot v i (mul m t) = m * dot v i t
  | [], _ => rfl
  | a :: t, i => by
    show m * a * v i + dot v (i + 1) (mul m t) = m * (a * v i + dot v (i + 1) t)
    rw [dot_mul m t, Nat.mul_add, Nat.mul_assoc]

theorem dot_isZ : ∀ (t : Lin) (i : Nat), isZ t = true → dot v i t = 0
  | [], _, _ => rfl
  | a :: t, i, h => by
    simp only [isZ, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1, Nat.zero_mul, dot_isZ t (i + 1) h.2]

theorem dot_sub : ∀ (s t : Lin) (i : Nat), le s t = true → dot v i t = dot v i s + dot v i (sub t s)
  | [], [], _, _ => rfl
  | [], b :: t, i, _ => by simp only [sub, dot, Nat.zero_add]
  | a :: s, [], i, h => by
    simp only [le, Bool.and_eq_true, beq_iff_eq] at h
    have := dot_sub s [] (i + 1) h.2
    simp only [dot, h.1] at this ⊢
    cases s <;> simp only [sub, dot] at this ⊢ <;> omega
  | a :: s, b :: t, i, h => by
    simp only [le, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [sub, dot, dot_sub s t (i + 1) h.2]
    have : b * v i = a * v i + (b - a) * v i := by rw [← Nat.add_mul, Nat.add_sub_cancel' h.1]
    omega

theorem val_add (s t : Lin) : val v (add s t) = val v s + val v t := dot_add v s t 0
theorem val_mul (m : Nat) (t : Lin) : val v (mul m t) = m * val v t := dot_mul v m t 0
theorem val_isZ {t : Lin} (h : isZ t = true) : val v t = 0 := dot_isZ v t 0 h
theorem val_sub {s t : Lin} (h : le s t = true) : val v t = val v s + val v (sub t s) := dot_sub v s t 0 h

theorem dot_var : ∀ (x i : Nat), dot v i (var x) = v (x + i)
  | 0, i => by simp only [var, dot, Nat.one_mul, Nat.zero_add, Nat.add_zero]
  | x + 1, i => by simp only [var, dot, Nat.zero_mul, Nat.zero_add, dot_var x (i + 1)]; congr 1; omega

theorem val_var (x : Nat) : val v (var x) = v x := dot_var v x 0
end

/-! ## Lists of sizes -/

/-- One entry: a number; `6 (2 t + 3) + c`; `u y + 5 t + c`, where y is variable 3; `t` words; the pieces `5^(2 t + 2)`. -/
inductive It where
  | n (c : Nat) | B (t : Lin) (c : Nat) | L (u : Nat) (t : Lin) (c : Nat) | W (t : Lin) | F (t : Lin)
  deriving DecidableEq, Repr

variable (v : Env)

def It.den : It → List Nat
  | .n c => [c]
  | .B t c => [6 * (2 * val v t + 3) + c]
  | .L u t c => [u * v 3 + 5 * val v t + c]
  | .W t => w (val v t)
  | .F t => List.replicate (2 * val v t + 2) 5

def den (t : List Nat) : List It → List Nat
  | [] => t
  | a :: s => a.den v ++ den t s

/-- A row of words. -/
def It.isW : It → Bool
  | .W _ => true | _ => false

/-- How many. -/
def It.many : It → Nat
  | .W t => val v t | _ => 0

theorem den_isW {a : It} (h : a.isW = true) : a.den v = w (a.many v) := by cases a <;> first | rfl | cases h

theorem comm_rep (n a : Nat) (l : List Nat) : List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  rw [rep_snoc]; rfl

/-- Entries that are carried to the left as they are. -/
def It.moves : It → Bool
  | .n _ => false | .L _ _ 0 => false | _ => true

/-- The number that a row repeats. -/
def It.run : It → Option Nat
  | .W _ => some 6 | .F _ => some 5 | _ => none

theorem den_run {a : It} {x : Nat} (h : a.run = some x) : ∃ n, a.den v = List.replicate n x := by
  cases a <;> cases h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ## Normal form: single 6s in front of the rows of words, single 5s in front of the pieces -/

def consR (x : Nat) (a : It) : List It → List It
  | .n c :: s => if c = x then .n c :: consR x a s else a :: .n c :: s
  | s => a :: s

theorem den_consR {a : It} {x : Nat} (h : a.run = some x) (t : List Nat) (s : List It) :
    den v t (consR x a s) = den v t (a :: s) := by
  fun_induction consR x a s with
  | case1 s ih =>
    obtain ⟨n, e⟩ := den_run v h
    show x :: den v t (consR x a s) = a.den v ++ x :: den v t s
    rw [ih]; show x :: (a.den v ++ _) = _
    rw [e, comm_rep]
  | case2 => rfl
  | case3 => rfl

def norm : List It → List It
  | [] => []
  | a :: s =>
    match a.run with
    | some x => consR x a (norm s)
    | none => a :: norm s

theorem den_norm (t : List Nat) (s : List It) : den v t (norm s) = den v t s := by
  fun_induction norm s with
  | case1 => rfl
  | case2 a s x h ih => rw [den_consR v h]; simp only [den, ih]
  | case3 a s h ih => simp only [den, ih]

/-- One more entry in front of a list in normal form. -/
def push (a : It) (s : List It) : List It :=
  match a.run with
  | some x => consR x a s
  | none => a :: s

theorem den_push (t : List Nat) (a : It) (s : List It) : den v t (push a s) = den v t (a :: s) := by
  unfold push
  split
  · rename_i h; exact den_consR v h t s
  · rfl

/-! ## Moves -/

/-- `c` more 1s on the first number; `o`: the list goes on after its end. -/
def bumpI (o : Bool) (c : Nat) : List It → Option (List It)
  | [] => if o then none else some [.n c]
  | .n a :: s => some (.n (c + a) :: s)
  | .B t a :: s => some (.B t (c + a) :: s)
  | .L u t a :: s => some (.L u t (c + a) :: s)
  | _ => none

theorem bumpI_sound {o : Bool} {t : List Nat} (ho : o = false → t = []) {c : Nat} {s s' : List It}
    (h : bumpI o c s = some s') : den v t s' = bump c (den v t s) := by
  unfold bumpI at h
  split at h
  · split at h
    · cases h
    · rename_i hb; cases h; rw [ho (by simpa using hb)]; rfl
  · cases h; rfl
  · cases h; simp only [den, It.den, bump, List.cons_append, List.nil_append, hd, List.tail_cons]; congr 1; omega
  · cases h; simp only [den, It.den, bump, List.cons_append, List.nil_append, hd, List.tail_cons]; congr 1; omega
  · cases h

/-- State, left, right in front of `X`, and the passes made: `a + b`. -/
abbrev Sta := S × List It × List It × Nat × Lin

/-- The single 5s in front. -/
def fives : List It → Nat × List It
  | .n 5 :: s => ((fives s).1 + 1, (fives s).2)
  | s => (0, s)

def ns (i c : Nat) : List It := List.replicate i (.n c)

theorem den_ns (t : List Nat) (c : Nat) (s : List It) : ∀ i, den v t (ns i c ++ s) = List.replicate i c ++ den v t s
  | 0 => rfl
  | i + 1 => by
    show c :: den v t (ns i c ++ s) = _
    rw [den_ns t c s i]; rfl

theorem fives_eq : ∀ s, s = ns (fives s).1 5 ++ (fives s).2
  | .n 5 :: s => by
    show It.n 5 :: s = It.n 5 :: (ns (fives s).1 5 ++ (fives s).2)
    rw [← fives_eq s]
  | [] => rfl
  | .n 0 :: _ | .n 1 :: _ | .n 2 :: _ | .n 3 :: _ | .n 4 :: _ | .n (_ + 6) :: _ => rfl
  | .B _ _ :: _ | .L _ _ _ :: _ | .W _ :: _ | .F _ :: _ => rfl

/-- Only words and fours. -/
def low : List It → Bool
  | [] => true
  | .n 4 :: s => low s
  | .n 6 :: s => low s
  | .W _ :: s => low s
  | _ => false

/-- Words and separators with a word in front, or nothing: a pass over it and `X` is a pass over `X`. -/
def light : List It → Bool
  | [] => true
  | .n 6 :: s => low s
  | _ => false

/-- `t` words, `2 t + 2` pieces. -/
def wr (t : Lin) : List It := if isZ t then [] else [.W t]
def fr (t : Lin) : List It := if isZ t then [.n 5, .n 5] else [.F t]

/-- The number `5 t + k` larger. -/
def growI (t : Lin) (k : Nat) : It → Option It
  | .n c => some (.L 0 t (c + k))
  | .L u s c => some (.L u (add s t) (c + k))
  | _ => none

/-- Words, then two empty blocks and a number. -/
def toNum : List It → Option (List It × It × List It)
  | .n 6 :: s => (toNum s).map fun x => (.n 6 :: x.1, x.2)
  | .W r :: s => (toNum s).map fun x => (.W r :: x.1, x.2)
  | .n 0 :: .n 0 :: d :: s => some ([], d, s)
  | _ => none

/-- All rounds over the pieces in front of a block of words: each takes a word there and makes two. -/
def loopW (t : Lin) (p : List It) : Option (List It) :=
  match p with
  | .n 6 :: p' => (toNum p').bind fun x => (growI t 5 x.2.1).map fun d => .n 6 :: .n 6 :: (wr t ++ (x.1 ++ .n 0 :: .n 0 :: d :: x.2.2))
  | _ => none

/-- `n + t` words, then two empty blocks and a number. -/
def blk : List It → Option (Nat × Lin × It × List It)
  | .n 6 :: s => (blk s).map fun x => (x.1 + 1, x.2)
  | .W t :: s => (blk s).map fun x => (x.1, add t x.2.1, x.2.2)
  | .n 0 :: .n 0 :: d :: s => some (0, [], d, s)
  | _ => none

/-- Words and separators up to the last separator, and the block behind it. -/
def last : List It → Option (List It × Nat × Lin × It × List It)
  | .n 4 :: s =>
    match last s with
    | some x => some (.n 4 :: x.1, x.2)
    | none => (blk s).map fun x => ([.n 4], x)
  | .n 6 :: s => (last s).map fun x => (.n 6 :: x.1, x.2)
  | .W t :: s => (last s).map fun x => (.W t :: x.1, x.2)
  | _ => none

/-- The questions: is x zero, x mod m, is x at most y; or a new name for the number at the head. -/
inductive Sp where
  | low (x : Nat) | mod (x m : Nat) | cmp (x y : Nat) | fresh
  deriving DecidableEq, Repr

/-- A result, a question, or nothing. -/
inductive Rs (α : Type) where
  | no | ok (a : α) | ask (s : Sp)

/-- The first variable in t. -/
def first : Lin → Nat
  | 0 :: s => first s + 1
  | _ => 0

/-- As many rounds over the pieces as the last block has words, or all: each takes a word there and makes two in front.
What is left of the pieces, and the list on the right. -/
def loopL (t : Lin) (p : List It) : Rs (List It × List It) :=
  match p with
  | .n 6 :: p' =>
    match last p' with
    | none => .no
    | some (h, n, T, d, s) =>
      if le t T && Nat.ble 1 n then
        match growI t 5 d with
        | none => .no
        | some d => .ok ([], .n 6 :: .n 6 :: (wr (mul 2 t) ++ .n 6 :: (h ++ (ns (n - 1) 6 ++ (wr (sub T t) ++ .n 0 :: .n 0 :: d :: s)))))
      else if isZ (low2 t T) then
        if isZ T then .no else if isZ t then .ask (.low (first T)) else .ask (.cmp (first t) (first T))
      else
        match growI (low2 t T) 0 d, le (low2 t T) t, le (low2 t T) T with
        | some d, true, true => .ok (fr (sub t (low2 t T)),
            wr (mul 2 (low2 t T)) ++ .n 6 :: (h ++ (ns n 6 ++ (wr (sub T (low2 t T)) ++ .n 0 :: .n 0 :: d :: s))))
        | _, _, _ => .no
  | _ => .no

/-- All rounds over the pieces at once: over a block of words, over words and separators in front of a block, or over words
and separators in front of `X`, with `t + 1` passes. -/
def loopA (e : Bool) (l p : List It) (a : Nat) (b : Lin) : Rs Sta :=
  match l with
  | .n 1 :: .n 6 :: l' =>
    match fives l' with
    | (i, .F t :: s) =>
      match loopW t p with
      | some p' => .ok (.A, .n 1 :: .n 6 :: (ns i 5 ++ s), p', a, b)
      | none =>
        match loopL t p with
        | .ok (r, p') => .ok (.A, .n 1 :: .n 6 :: (ns i 5 ++ (r ++ s)), p', a, b)
        | .ask q => .ask q
        | .no => if e && light p then
            .ok (.A, .n 1 :: .n 6 :: (ns i 5 ++ s), .n 6 :: .n 6 :: (wr (mul 2 t) ++ p), a + 1, add b t) else .no
    | _ => .no
  | _ => .no

def stepA (o e : Bool) (l p : List It) (a : Nat) (b : Lin) : Option Sta :=
  match p with
  | [] => if e = false then (bumpI o 1 l).map fun l' => (.C, l', [.n 1], a, b) else
    match l with
    | .n 1 :: .n (c + 2) :: s => some (.C, .n (c + 1) :: s, [.n 4], a + 1, b)
    | .n 1 :: .B t (c + 1) :: s => some (.C, .B t c :: s, [.n 4], a + 1, b)
    | .n 1 :: .L u t (c + 2) :: s => some (.C, .L u t (c + 1) :: s, [.n 4], a + 1, b)
    | _ => none
  | .n (c + 1) :: p' => (bumpI o c l).map fun l' => (.A, .n 1 :: l', p', a, b)
  | .n 0 :: .n 0 :: p' => (bumpI o 1 l).bind fun l' => (bumpI e 1 p').map fun p'' => (.C, l', p'', a, b)
  | .n 0 :: .n (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .n c :: p', a, b)
  | .n 0 :: .B t (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .B t c :: p', a, b)
  | .n 0 :: .L u t (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .L u t c :: p', a, b)
  | .n 0 :: [] => if e = false then (bumpI o 1 l).map fun l' => (.C, l', [.n 1], a, b) else none
  | .n 0 :: _ => none
  | x :: p' =>
    match l with
    | .n 1 :: l' => if x.moves then some (.A, .n 1 :: push x l', p', a, b) else none
    | _ => none

/-- The words in front of `l`, put onto `p`. -/
def sw : List It → List It → List It × List It
  | .n 6 :: l, p => sw l (.n 6 :: p)
  | .W r :: l, p => sw l (push (.W r) p)
  | l, p => (l, p)

/-- Everything in front of `p` that a pass does not change, put onto `l`. -/
def carry : List It → List It → List It × List It
  | l, .n (c + 1) :: p => carry (.n (c + 1) :: l) p
  | l, x :: p => if x.moves then carry (push x l) p else (l, x :: p)
  | l, [] => (l, [])

/-- The head goes right as far as it can. -/
def longA (l p : List It) (a : Nat) (b : Lin) : Option Sta :=
  match l, p with
  | _, [] => none
  | _, .n 0 :: _ => none
  | .n 1 :: l, p => match carry l p with
    | (l, p) => some (.A, .n 1 :: l, p, a, b)
  | _, _ => none

/-- One less, for a number of at least two. -/
def dec : It → Option It
  | .n (m + 2) => some (.n (m + 1))
  | .B t (m + 1) => some (.B t m)
  | .L u t (m + 2) => some (.L u t (m + 1))
  | _ => none

/-- Coming back over words: to the next number, or, with pieces behind them, all rounds at once, `2 j + 2` or an explicit
number of pieces: they become words, and the number at the turn grows. -/
def longC (e : Bool) (l p : List It) (a : Nat) (b : Lin) : Option Sta :=
  match l, p with
  | .n 5 :: l, .n 4 :: p =>
    match sw l p with
    | (x :: s, p) => (dec x).map fun y => (.C, y :: s, .n 4 :: .n 6 :: p, a, b)
    | _ => none
  | .n 6 :: l, p =>
    match sw l [] with
    | (r, x) =>
      match fives r, p with
      | (i, .F y :: s), d :: p =>
        (growI y 5 d).map fun d => (.C, .n 6 :: .n 6 :: (wr y ++ (x ++ (ns i 5 ++ s))), d :: p, a, b)
      | (i + 2, s), p =>
        (bumpI e (5 * (i / 2 + 1)) p).map fun p => (.C, .n 6 :: (ns (i / 2 + 1) 6 ++ (x ++ (ns (i % 2) 5 ++ s))), p, a, b)
      | _, p =>
        match r with
        | y :: s => (dec y).bind fun y => (bumpI e 1 p).map fun p => (.C, y :: s, .n 4 :: (x ++ .n 0 :: .n 0 :: p), a, b)
        | _ => none
  | _, _ => none

def stepC (o e : Bool) (l p : List It) (a : Nat) (b : Lin) : Option Sta :=
    match l with
    | .n 1 :: s => (bumpI e 2 p).map fun p' => (.E, s, p', a, b)
    | .n 2 :: s => (bumpI e 3 p).map fun p' => (.C, s, p', a, b)
    | .n 3 :: s => (bumpI e 1 p).bind fun p' => (bumpI o 2 s).map fun s' => (.E, s', .n 0 :: p', a, b)
    | .n 4 :: s => (bumpI e 2 p).bind fun p' => (bumpI o 1 s).map fun s' => (.A, s', .n 1 :: p', a, b)
    | .n 5 :: s =>
      match s, p with
      | x :: s', .n 4 :: p' =>
        if x.isW then some (.C, .n 5 :: s', .n 4 :: push x p', a, b)
        else (bumpI e 2 p).bind fun p' => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: .n 0 :: p', a, b)
      | _, _ => (bumpI e 2 p).bind fun p' => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: .n 0 :: p', a, b)
    | .n 6 :: s =>
      match s with
      | x :: .n (m + 2) :: s' =>
        if x.isW then (bumpI e 1 p).map fun p' => (.C, .n (m + 1) :: s', .n 4 :: x :: .n 0 :: .n 0 :: p', a, b)
        else (bumpI e 1 p).bind fun p' => (bumpI o 1 s).map fun s' =>
          (.E, s', .n 0 :: .n 0 :: .n 0 :: .n 0 :: .n 0 :: p', a, b)
      | _ => (bumpI e 1 p).bind fun p' => (bumpI o 1 s).map fun s' =>
          (.E, s', .n 0 :: .n 0 :: .n 0 :: .n 0 :: .n 0 :: p', a, b)
    | .n (m + 7) :: s => (bumpI e 1 p).map fun p' => (.C, .n (m + 1) :: s, .n 4 :: p', a, b)
    | .B t (m + 1) :: s => (bumpI e 1 p).map fun p' => (.C, .n (m + 1) :: s, .n 4 :: norm (fr t ++ p'), a, b)
    | .L u t c :: s =>
      if u % 12 == 0 && t.all (· % 12 == 0) && Nat.ble 19 c then
        (bumpI e 1 p).map fun p' => (.C, .n ((c - 1) % 6 + 1) :: s,
          .n 4 :: (ns ((c - 19) / 6) 5 ++ norm (fr (add (mul (u / 12) (var 3)) (t.map (5 * · / 12))) ++ p')), a, b)
      else none
    | _ => none

def stepE (o e : Bool) (l p : List It) (a : Nat) (b : Lin) : Option Sta :=
  match l with
  | [] => if o then none else some (.A, [.n 1], p, a, b)
  | .n 0 :: s => (bumpI o 1 s).map fun s' => (.A, s', p, a, b)
  | .n 1 :: s => (bumpI e 1 p).bind fun p' => (bumpI o 1 s).map fun s' => (.A, s', p', a, b)
  | .n 2 :: s => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: p, a, b)
  | .n (m + 3) :: s => some (.A, .n (m + 1) :: s, .n 1 :: p, a, b)
  | .B t (m + 3) :: s => some (.A, .B t (m + 1) :: s, .n 1 :: p, a, b)
  | .L u t (m + 3) :: s => some (.A, .L u t (m + 1) :: s, .n 1 :: p, a, b)
  | _ => none

/-- A long move writes its result out in full. -/
def full (s : Sta) : Option Sta :=
  SymRun.strict (norm s.2.1) fun l => SymRun.strict (norm s.2.2.1) fun p => some (s.1, l, p, s.2.2.2)

/-! ## Questions -/

def coef : Lin → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: s, x + 1 => coef s x

def drop : Lin → Nat → Lin
  | [], _ => []
  | _ :: s, 0 => 0 :: s
  | a :: s, x + 1 => a :: drop s x

/-- `s` with `t + c` for the variable x, without the constant. -/
def put (x : Nat) (t s : Lin) : Lin := if coef s x == 0 then s else add (drop s x) (mul (coef s x) t)

/-- `t + c` for the variable x in one entry. -/
def putI (x : Nat) (t : Lin) (c : Nat) : It → Option (List It)
  | .n a => some [.n a]
  | .W s => some (ns (coef s x * c) 6 ++ wr (put x t s))
  | .F s => some (ns (2 * (coef s x * c)) 5 ++ fr (put x t s))
  | .B s a => some [.B (put x t s) (a + 12 * (coef s x * c))]
  | .L u s a =>
    if u == 0 || x != 3 then some [.L u (put x t s) (a + 5 * (coef s x * c))]
    else match t with
      | [] => some [.L 0 (put x t s) (a + 5 * (coef s x * c) + u * c)]
      | [0, 0, 0, m] => some [.L (u * m) (put x t s) (a + 5 * (coef s x * c) + u * c)]
      | _ => none

def putL (x : Nat) (t : Lin) (c : Nat) : List It → Option (List It)
  | [] => some []
  | a :: s => (putI x t c a).bind fun a' => (putL x t c s).map (a' ++ ·)

def putS (x : Nat) (t : Lin) (c : Nat) : Sta → Option Sta
  | (q, l, p, a, b) => (putL x t c l).bind fun l' => (putL x t c p).map fun p' =>
      (q, norm l', norm p', a + coef b x * c, put x t b)

/-- Does the entry not use variable 3? -/
def It.noY : It → Bool
  | .n _ => true
  | .W t => coef t 3 == 0
  | .F t => coef t 3 == 0
  | .B t _ => coef t 3 == 0
  | .L u t _ => u == 0 && coef t 3 == 0

/-- The variables and what is put for them, in each case. -/
def cases : Sp → Option (List (Nat × Lin × Nat))
  | .low x => some [(x, [], 0), (x, var x, 1)]
  | .mod x m => if m == 0 then none else some ((List.range m).map fun s => (x, mul m (var x), s))
  | .cmp x y => if x == y then none else some [(y, add (var x) (var y), 0), (x, add (var x) (var y), 1)]
  | .fresh => none

/-- The states in all cases. -/
def split (q : Sp) (s : Sta) : List (Option Sta) :=
  match q, s with
  | .fresh, (.C, .L 1 t c :: l, p, a, b) =>
    if coef t 3 == 0 && coef b 3 == 0 && l.all It.noY && p.all It.noY then [some (.C, .L 1 [] c :: l, p, a, b)] else [none]
  | q, s => match cases q with
    | some cs => cs.map fun z => putS z.1 z.2.1 z.2.2 s
    | none => [none]

/-- What to ask about an entry that is in the way. -/
def askI : It → Option Sp
  | .W t => some (.low (first t))
  | .F t => some (.low (first t))
  | .B t c => if c < 3 then some (.low (first t)) else none
  | .L _ t c => if c < 3 then some (.low (if isZ t then 3 else first t)) else none
  | .n _ => none

def askL : List It → Option Sp
  | [] => none
  | a :: s => match askI a with
    | some q => some q
    | none => askL s

/-- The first variable with a coefficient that 12 does not divide. -/
def rest12 : Lin → Nat → Option (Nat × Nat)
  | [], _ => none
  | a :: s, x => if a % 12 == 0 then rest12 s (x + 1) else some (x, 12 / Nat.gcd 12 a)

/-- No move fits: what to ask. -/
def ask : Sta → Rs Sta
  | (.C, .L u t _ :: _, _) =>
    if u % 12 != 0 then .ask (if u == 1 && !isZ t then .fresh else .mod 3 12)
    else match rest12 t 0 with
      | some (x, m) => .ask (.mod x m)
      | none => .ask (.low (if isZ t then 3 else first t))
  | (_, l, p, _) => match askL (l.take 2 ++ p.take 2) with
    | some q => .ask q
    | none => .no

def orAsk (s : Sta) : Option Sta → Rs Sta
  | some s' => .ok s'
  | none => ask s

/-- One move, or a question. -/
def stp (e : Bool) : Sta → Rs Sta
  | (q, l, p, a, b) =>
    match q with
    | .A => match loopA e l p a b with
      | .ok s => .ok ((full s).getD s)
      | .ask q => .ask q
      | .no => match longA l p a b with
        | some s => .ok s
        | none => orAsk (.A, l, p, a, b) (stepA false e l p a b)
    | .C => match longC e l p a b with
      | some s => .ok ((full s).getD s)
      | none => orAsk (.C, l, p, a, b) (stepC false e l p a b)
    | .E => orAsk (.E, l, p, a, b) (stepE false e l p a b)

/-- What stands behind the fixed prefix when the head is at the left end again. -/
def atHome : Sta → Option (List It × Nat × Lin)
  | (.E, [.n 1], .n 0 :: .n 0 :: .n 0 :: .n 6 :: .n 4 :: .n 5 :: p, a, b) => some (norm p, a, b)
  | _ => none

/-- `g` in all cases, the results in one list. -/
def every (g : Sta → Option (List (List It × Nat × Lin))) : List (Option Sta) → Option (List (List It × Nat × Lin))
  | [] => some []
  | none :: _ => none
  | some s :: r => match g s with
    | none => none
    | some o => (every g r).map (o ++ ·)

/-- All next visits of the left end. -/
def tree (e : Bool) : Nat → Sta → Option (List (List It × Nat × Lin))
  | 0, _ => none
  | f + 1, s =>
    match stp e s with
    | .no => none
    | .ask q => every (tree e f) (split q s)
    | .ok s' => match atHome s' with
      | some r => some [r]
      | none => tree e f s'

/-- The next visits after the one with the list `l`. -/
def play (e : Bool) (f : Nat) (l : List It) : Option (List (List It × Nat × Lin)) :=
  tree e f (.E, [.n 1], .n 0 :: .n 0 :: .n 0 :: .n 6 :: .n 4 :: .n 5 :: l, 0, [])

/-! ## Soundness -/

variable {v : Env} {X : Nat → List Nat} {M : Nat} {o e : Bool} {L : List Nat}

def denS (v : Env) (L : List Nat) (X : Nat → List Nat) (s : Sta) : Conf :=
  (s.1, den v L s.2.1, den v (X (s.2.2.2.1 + val v s.2.2.2.2)) s.2.2.1)

/-- The number of passes. -/
def Sta.cnt (v : Env) (s : Sta) : Nat := s.2.2.2.1 + val v s.2.2.2.2

theorem low_mem : ∀ {p : List It}, low p = true → ∃ q : List Nat, (∀ z ∈ q, z = 4 ∨ z = 6) ∧ ∀ t, den v t p = q ++ t := by
  have app6 : ∀ (n : Nat) {q : List Nat}, (∀ z ∈ q, z = 4 ∨ z = 6) → ∀ z ∈ w n ++ q, z = 4 ∨ z = 6 := fun n q h z hz =>
    (List.mem_append.1 hz).elim (fun h => .inr (List.eq_of_mem_replicate h)) (h z)
  intro p h
  fun_induction low p with
  | case1 => exact ⟨[], by simp, fun _ => rfl⟩
  | case2 s ih => have ⟨q, h1, h2⟩ := ih h; exact ⟨4 :: q, by simpa using h1, fun t => congrArg (4 :: ·) (h2 t)⟩
  | case3 s ih => have ⟨q, h1, h2⟩ := ih h; exact ⟨6 :: q, by simpa using h1, fun t => congrArg (6 :: ·) (h2 t)⟩
  | case4 r s ih =>
    have ⟨q, h1, h2⟩ := ih h
    exact ⟨w (val v r) ++ q, app6 _ h1, fun t => by rw [List.append_assoc, ← h2 t]; rfl⟩
  | case5 => cases h

theorem light_far {p : List It} (h : light p = true) (hX : Far X M) : Far (fun n => den v (X n) p) M := by
  intro n hn
  unfold light at h
  split at h
  · exact hX n hn
  · rename_i s
    obtain ⟨q, h1, h2⟩ := low_mem (v := v) h
    have := Step.low (hX.step hn) q h1
    simp only [den, It.den, h2]
    exact this
  · cases h

theorem tok_go {x : It} (h : x.moves = true) (t : List Nat) (l p : List It) :
    Gos (.A, den v L (.n 1 :: l), den v t (x :: p)) (.A, den v L (.n 1 :: x :: l), den v t p) := by
  have h3 := carry_go (x.den v) (den v L l) (den v t p) (by
    cases x <;> first | (cases h; done) | (intro i hi; simp [It.den, w] at hi; omega; done) | (rename_i u t c; cases c with
      | zero => cases h
      | succ c => intro i hi; simp only [It.den, List.mem_singleton] at hi; omega))
  rw [show (x.den v).reverse = x.den v by cases x <;> first | (cases h; done) | simp [It.den, w]] at h3
  exact ⟨_, h3⟩

theorem row_go {x : It} (h : x.isW = true) (t : List Nat) (l p : List It) :
    Gos (.C, den v L (.n 5 :: x :: l), den v t (.n 4 :: p)) (.C, den v L (.n 5 :: l), den v t (.n 4 :: x :: p)) := by
  have h1 := cross5_go (x.many v) (den v L l) (den v t p)
  rw [← show x.den v = List.replicate (x.many v) 6 from den_isW v h] at h1
  exact ⟨_, h1⟩

theorem den_wr (t : List Nat) (T : Lin) (q : List It) : den v t (wr T ++ q) = w (val v T) ++ den v t q := by
  unfold wr
  split
  · rename_i h; rw [val_isZ v h]; rfl
  · rfl

theorem den_fr (t : List Nat) (T : Lin) (q : List It) : den v t (fr T ++ q) = List.replicate (2 * val v T + 2) 5 ++ den v t q := by
  unfold fr
  split
  · rename_i h; rw [val_isZ v h]; rfl
  · rfl

theorem cut_go (T : Lin) (m : Nat) (L r : List Nat) :
    Gos (.C, (6 * (2 * val v T + 3) + (m + 1)) :: L, r) (.C, (m + 1) :: L, 4 :: (List.replicate (2 * val v T + 2) 5 ++ bump 1 r)) := by
  have h := crossC_go m L (2 * val v T + 2) r
  rw [show m + 1 + 6 * (2 * val v T + 2 + 1) = 6 * (2 * val v T + 3) + (m + 1) by omega] at h
  exact ⟨_, h⟩

theorem growI_sound {T : Lin} {k : Nat} {d d' : It} (h : growI T k d = some d') :
    ∃ c, d.den v = [c] ∧ d'.den v = [5 * val v T + k + c] := by
  unfold growI at h
  split at h
  · cases h
    refine ⟨_, rfl, ?_⟩
    simp only [It.den, Nat.zero_mul, Nat.zero_add]; congr 1; omega
  · cases h
    refine ⟨_, rfl, ?_⟩
    simp only [It.den, val_add]; congr 1; omega
  · cases h

theorem toNum_sound (t : List Nat) {p : List It} {x : List It × It × List It} (h : toNum p = some x) :
    ∃ c, den v t p = w c ++ 0 :: 0 :: (x.2.1.den v ++ den v t x.2.2) ∧ ∀ q, den v t (x.1 ++ q) = w c ++ den v t q := by
  fun_induction toNum p generalizing x with
  | case1 s ih =>
    obtain ⟨z, hz, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨c, h1, h2⟩ := ih hz
    exact ⟨c + 1, congrArg (6 :: ·) h1, fun q => congrArg (6 :: ·) (h2 q)⟩
  | case2 r s ih =>
    obtain ⟨z, hz, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨c, h1, h2⟩ := ih hz
    refine ⟨c + val v r, ?_, fun q => ?_⟩
    · rw [← w_app, ← h1]; rfl
    · rw [← w_app, ← h2]; rfl
  | case3 d s => cases h; exact ⟨0, rfl, fun q => rfl⟩
  | case4 => cases h

theorem loopW_sound {x : Lin} {p p' : List It} (h : loopW x p = some p') (l t : List Nat) :
    Gos (.A, 1 :: 6 :: (List.replicate (2 * (val v x + 1)) 5 ++ l), den v t p) (.A, 1 :: 6 :: l, den v t p') := by
  unfold loopW at h
  split at h
  · rename_i p0
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨c, h1, h2⟩ := toNum_sound (v := v) t hz
    obtain ⟨u, h3, h4⟩ := growI_sound (v := v) hd
    have h5 := words_go l (den v t z.2.2) (val v x + 1) c u
    rw [show den v t (.n 6 :: p0) = w (c + 1) ++ 0 :: 0 :: u :: den v t z.2.2 by
      show 6 :: den v t p0 = _
      rw [h1, h3]; rfl]
    refine h5.of_eq ?_
    show _ = (S.A, _, w 2 ++ den v t _)
    rw [den_wr, h2, w_app, w_app, show c + 1 + (val v x + 1) = c + val v x + 2 by omega]
    show _ = (S.A, _, w _ ++ 0 :: 0 :: (d.den v ++ _))
    rw [h4]; rfl
  · cases h

theorem blk_sound {p s : List It} {n : Nat} {T : Lin} {d : It} (h : blk p = some (n, T, d, s)) (t : List Nat) :
    den v t p = w (n + val v T) ++ 0 :: 0 :: (d.den v ++ den v t s) := by
  fun_induction blk p generalizing n T with
  | case1 p ih =>
    obtain ⟨⟨n', T', d', s'⟩, hz, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    show 6 :: den v t p = _
    rw [ih hz]
    show _ = w (n' + 1 + val v T) ++ _
    rw [show n' + 1 + val v T = n' + val v T + 1 by omega]; rfl
  | case2 r p ih =>
    obtain ⟨⟨n', T', d', s'⟩, hz, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    show w (val v r) ++ den v t p = _
    rw [ih hz, w_app]
    show _ = w (n' + val v (add r T')) ++ _
    rw [val_add]; congr 2; omega
  | case3 d p => cases h; rfl
  | case4 => cases h

theorem last_sound {p h s : List It} {n : Nat} {T : Lin} {d : It} (hl : last p = some (h, n, T, d, s)) :
    ∃ q : List Nat, (∀ z ∈ q, z = 4 ∨ z = 6) ∧ (∀ t, den v t p = q ++ (w (n + val v T) ++ 0 :: 0 :: (d.den v ++ den v t s))) ∧
      ∀ t m, den v t (h ++ m) = q ++ den v t m := by
  fun_induction last p generalizing h with
  | case1 p x hx ih =>
    obtain ⟨h', n', T', d', s'⟩ := x
    cases hl
    obtain ⟨q, h1, h2, h3⟩ := ih hx
    exact ⟨4 :: q, by simpa using h1, fun t => congrArg (4 :: ·) (h2 t), fun t m => congrArg (4 :: ·) (h3 t m)⟩
  | case2 p hx ih =>
    obtain ⟨⟨n', T', d', s'⟩, hz, hl⟩ := Option.map_eq_some_iff.1 hl
    cases hl
    exact ⟨[4], by simp, fun t => congrArg (4 :: ·) (blk_sound hz t), fun t m => rfl⟩
  | case3 p ih =>
    obtain ⟨⟨h', n', T', d', s'⟩, hz, hl⟩ := Option.map_eq_some_iff.1 hl
    cases hl
    obtain ⟨q, h1, h2, h3⟩ := ih hz
    exact ⟨6 :: q, by simpa using h1, fun t => congrArg (6 :: ·) (h2 t), fun t m => congrArg (6 :: ·) (h3 t m)⟩
  | case4 r p ih =>
    obtain ⟨⟨h', n', T', d', s'⟩, hz, hl⟩ := Option.map_eq_some_iff.1 hl
    cases hl
    obtain ⟨q, h1, h2, h3⟩ := ih hz
    refine ⟨w (val v r) ++ q, fun z hz => ?_, fun t => ?_, fun t m => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact .inr (List.eq_of_mem_replicate hz)
      · exact h1 z hz
    · rw [List.append_assoc, ← h2 t]; rfl
    · rw [List.append_assoc, ← h3 t m]; rfl
  | case5 => cases hl

/-- `i` rounds in front of a block that has at least i words. -/
theorem block_go (q : List Nat) (hq : ∀ z ∈ q, z = 4 ∨ z = 6) (l r : List Nat) (i C d : Nat) (hi : i ≤ C) :
    Gos (.A, 1 :: 6 :: (List.replicate (2 * i) 5 ++ l), 6 :: (q ++ (w C ++ 0 :: 0 :: d :: r)))
      (.A, 1 :: 6 :: l, w (2 * i) ++ 6 :: (q ++ (w (C - i) ++ 0 :: 0 :: (5 * i + d) :: r))) := by
  have hf : Far (fun n => 6 :: (q ++ (w (C - n) ++ 0 :: 0 :: (5 * n + d) :: r))) C := by
    intro n hn
    refine Step.low (fun y l => ?_) q hq
    have h := pass [] (C - (n + 1)) y l ((5 * n + d) :: r)
    rw [show C - (n + 1) + 1 = C - n by omega] at h
    refine h.of_eq ?_
    rw [show 5 * (n + 1) + d = 5 + (5 * n + d) by omega]; rfl
  have h := loop_go hf l i 0 (by omega)
  simp only [Nat.zero_add, Nat.sub_zero, Nat.mul_zero] at h
  exact h

theorem loopL_sound {x : Lin} {p p' r : List It} (h : loopL x p = .ok (r, p')) (l t : List Nat) :
    ∃ k, (∀ m q, den v m (r ++ q) = List.replicate k 5 ++ den v m q) ∧
      Gos (.A, 1 :: 6 :: (List.replicate (2 * (val v x + 1)) 5 ++ l), den v t p) (.A, 1 :: 6 :: (List.replicate k 5 ++ l), den v t p') := by
  unfold loopL at h
  split at h
  · rename_i p0
    split at h
    · cases h
    · rename_i h0 n T d s hl
      obtain ⟨q, hq, h1, h2⟩ := last_sound (v := v) hl
      rw [show den v t (.n 6 :: p0) = 6 :: den v t p0 from rfl, h1]
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        have hT := val_sub v hc.1
        split at h
        · cases h
        · rename_i d' hd
          cases h
          obtain ⟨u, h3, h4⟩ := growI_sound (v := v) hd
          have h5 := block_go q hq l (den v t s) (val v x + 1) (n + val v T) u (by omega)
          rw [h3]
          refine ⟨0, fun _ _ => rfl, h5.of_eq ?_⟩
          show _ = (S.A, _, w 2 ++ den v t _)
          rw [den_wr, val_mul, w_app, show 2 * val v x + 2 = 2 * (val v x + 1) by omega]
          show _ = (S.A, _, w _ ++ 6 :: den v t _)
          rw [h2, den_ns, den_wr]
          show _ = (S.A, _, w _ ++ 6 :: (q ++ (w _ ++ (w _ ++ 0 :: 0 :: (d'.den v ++ den v t s)))))
          rw [h4, w_app, show n + val v T - (val v x + 1) = val v (sub T x) + (n - 1) by omega,
            show 5 * (val v x + 1) + u = 5 * val v x + 5 + u by omega]
          rfl
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · split at h
          · rename_i d' hd hx hT
            cases h
            have hx := val_sub v hx
            have hT := val_sub v hT
            obtain ⟨u, h3, h4⟩ := growI_sound (v := v) hd
            generalize low2 x T = y at *
            have h5 := block_go q hq (List.replicate (2 * val v (sub x y) + 2) 5 ++ l) (den v t s) (val v y) (n + val v T) u (by omega)
            rw [h3]
            rw [← List.append_assoc, List.replicate_append_replicate,
              show 2 * val v y + (2 * val v (sub x y) + 2) = 2 * (val v x + 1) by omega] at h5
            refine ⟨_, fun m q => den_fr m _ q, h5.of_eq ?_⟩
            rw [den_wr, val_mul]
            show _ = (S.A, _, w _ ++ 6 :: den v t _)
            rw [h2, den_ns, den_wr]
            show _ = (S.A, _, w _ ++ 6 :: (q ++ (w _ ++ (w _ ++ 0 :: 0 :: (d'.den v ++ den v t s)))))
            rw [h4, w_app, show n + val v T - val v y = val v (sub T y) + n by omega]
            rfl
          · cases h
  · cases h

theorem loopA_sound (hX : e = true → Far X M) {l p : List It} {a : Nat} {b : Lin} {s : Sta} (h : loopA e l p a b = .ok s) :
    a + val v b ≤ s.cnt v ∧ (s.cnt v ≤ M → Gos (.A, den v L l, den v (X (a + val v b)) p) (denS v L X s)) := by
  unfold loopA at h
  split at h
  · rename_i l'
    split at h
    · rename_i i x s0 hs
      have e1 := fives_eq l'
      rw [hs] at e1
      have e2 : ∀ q, den v L (.n 1 :: .n 6 :: (ns i 5 ++ q)) = 1 :: 6 :: (List.replicate i 5 ++ den v L q) := fun q => by
        show 1 :: 6 :: den v L (ns i 5 ++ q) = _
        rw [den_ns]
      rw [e1, e2]
      show _ ∧ (_ → Gos (.A, 1 :: 6 :: (_ ++ (List.replicate (2 * val v x + 2) 5 ++ _)), _) _)
      rw [swap5]
      split at h
      · rename_i p' hp
        cases h
        refine ⟨Nat.le_refl _, fun _ => ?_⟩
        simp only [denS]
        rw [e2]
        exact loopW_sound hp _ _
      · split at h
        · rename_i r p' hp
          cases h
          refine ⟨Nat.le_refl _, fun _ => ?_⟩
          obtain ⟨k, h1, h2⟩ := loopL_sound (v := v) hp (List.replicate i 5 ++ den v L s0) (X (a + val v b))
          simp only [denS]
          refine h2.of_eq ?_
          rw [e2, h1, ← List.append_assoc, ← List.append_assoc, List.replicate_append_replicate, List.replicate_append_replicate,
            Nat.add_comm]
        · cases h
        · split at h
          · rename_i hp
            simp only [Bool.and_eq_true] at hp
            obtain ⟨h1, h3⟩ := hp
            cases h
            have e3 : a + 1 + val v (add b x) = a + val v b + (val v x + 1) := by rw [val_add]; omega
            simp only [Sta.cnt, e3]
            refine ⟨by omega, fun hM => ?_⟩
            have h4 := loop_go (light_far (v := v) h3 (hX h1)) (List.replicate i 5 ++ den v L s0) (val v x + 1) _ hM
            simp only [denS, e3]
            rw [e2]
            refine h4.of_eq ?_
            show _ = (S.A, _, w 2 ++ den v _ _)
            rw [den_wr, val_mul, w_app]; rfl
          · cases h
    · cases h
  · cases h

theorem farB (hX : Far X M) {n : Nat} (h : n < M) (T : Lin) (c : Nat) (l : List Nat) :
    Gos (.A, 1 :: (6 * (2 * val v T + 3) + (c + 1)) :: l, X n) (.C, (6 * (2 * val v T + 3) + c) :: l, 4 :: X (n + 1)) := by
  have := hX n h (6 * (2 * val v T + 2) + c + 5) l
  rwa [show 6 * (2 * val v T + 2) + c + 5 + 2 = 6 * (2 * val v T + 3) + (c + 1) by omega,
    show 6 * (2 * val v T + 2) + c + 5 + 1 = 6 * (2 * val v T + 3) + c by omega] at this

theorem farL (hX : Far X M) {n : Nat} (h : n < M) (d c : Nat) {l : List Nat} :
    Gos (.A, 1 :: (d + (c + 2)) :: l, X n) (.C, (d + (c + 1)) :: l, 4 :: X (n + 1)) := hX n h (d + c) l

theorem stepA_sound (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) {l p : List It} {a : Nat} {b : Lin} {s : Sta} (ho : o = false → L = []) (h : stepA o e l p a b = some s) :
    a + val v b ≤ s.cnt v ∧ (s.cnt v ≤ M → Gos (.A, den v L l, den v (X (a + val v b)) p) (denS v L X s)) := by
  have e1 : a + 1 + val v b = a + val v b + 1 := by omega
  have blank : ∀ {p : List It}, e = false → den v (X (a + val v b)) p = [] ∨ den v (X (a + val v b)) p = [0] →
      ((bumpI o 1 l).map fun l' => ((.C, l', [.n 1], a, b) : Sta)) = some s →
      a + val v b ≤ s.cnt v ∧ (s.cnt v ≤ M → Gos (.A, den v L l, den v (X (a + val v b)) p) (denS v L X s)) := by
    intro p hc hp h
    obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound v ho hl]
    simp only [den, It.den, he hc] at hp ⊢
    rcases hp with hp | hp <;> rw [hp] <;> exact one_gos rfl
  unfold stepA at h
  split at h
  · split at h
    · rename_i hc; exact blank hc (.inl (he hc _)) h
    rename_i hc
    have hX := hX (by simpa using hc)
    split at h
    · cases h
      simp only [Sta.cnt, denS, e1]
      exact ⟨by omega, fun hM => hX _ (by omega) _ _⟩
    · cases h
      simp only [Sta.cnt, denS, e1]
      exact ⟨by omega, fun hM => farB hX (by omega) _ _ _⟩
    · cases h
      simp only [Sta.cnt, denS, e1]
      exact ⟨by omega, fun hM => farL hX (by omega) _ _⟩
    · cases h
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [show den v L (.n 1 :: l') = 1 :: den v L l' from rfl, bumpI_sound v ho hl]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p'', hp, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound v ho hl, bumpI_sound v (fun h => he h _) hp]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound v ho hl]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound v ho hl]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound v ho hl]
    exact one_gos rfl
  · split at h
    · rename_i hc; exact blank hc (.inr (congrArg (0 :: ·) (he hc _))) h
    · cases h
  · cases h
  · split at h
    · rename_i l'
      split at h
      · rename_i hx
        cases h
        exact ⟨Nat.le_refl _, fun _ => (tok_go hx _ _ _).of_eq (by
          show _ = (S.A, 1 :: den v L (push _ l'), _)
          rw [den_push]; rfl)⟩
      · cases h
    · cases h

theorem den_app (t : List Nat) (q : List It) : ∀ p : List It, den v t (p ++ q) = den v (den v t q) p
  | [] => rfl
  | a :: p => congrArg (a.den v ++ ·) (den_app t q p)

theorem sw_sound (l p : List It) : ∃ m, (∀ t, den v t l = w m ++ den v t (sw l p).1) ∧ ∀ t, den v t (sw l p).2 = w m ++ den v t p := by
  fun_induction sw l p with
  | case1 l p ih =>
    have ⟨m, h1, h2⟩ := ih
    refine ⟨m + 1, fun t => congrArg (6 :: ·) (h1 t), fun t => (h2 t).trans ?_⟩
    show w m ++ (w 1 ++ den v t p) = _
    rw [w_app, Nat.add_comm]
  | case2 r l p ih =>
    have ⟨m, h1, h2⟩ := ih
    refine ⟨m + val v r, fun t => ?_, fun t => ?_⟩
    · rw [← w_app, ← h1]; rfl
    · rw [h2, den_push, Nat.add_comm, ← w_app]; rfl
  | case3 => exact ⟨0, fun _ => rfl, fun _ => rfl⟩

theorem carry_sound (t : List Nat) (l p : List It) :
    Gos (.A, 1 :: den v L l, den v t p) (.A, 1 :: den v L (carry l p).1, den v t (carry l p).2) := by
  fun_induction carry l p with
  | case1 l c p ih => exact Gos.trans ⟨_, carry_go [c + 1] _ _ (by simp)⟩ ih
  | case2 l x p _ hx ih =>
    refine Gos.trans ((tok_go (v := v) (L := L) hx t l p).of_eq ?_) ih
    rw [den_push]; rfl
  | case3 => exact Gos.refl _
  | case4 => exact Gos.refl _

theorem longA_sound {l p : List It} {a : Nat} {b : Lin} {s : Sta} (h : longA l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.A, den v L l, den v (X (a + val v b)) p) (denS v L X s) := by
  unfold longA at h
  split at h
  · cases h
  · cases h
  · cases h; exact ⟨rfl, carry_sound _ _ _⟩
  · cases h

theorem dec_sound {x y : It} (h : dec x = some y) : ∃ z, x.den v = [z + 2] ∧ y.den v = [z + 1] := by
  unfold dec at h
  split at h <;> cases h
  · exact ⟨_, rfl, rfl⟩
  · rename_i t m
    refine ⟨6 * (2 * val v t + 2) + m + 5, ?_, ?_⟩ <;> simp only [It.den] <;> congr 1 <;> omega
  · exact ⟨_, rfl, rfl⟩

theorem longC_sound (he : e = false → ∀ n, X n = []) {l p : List It} {a : Nat} {b : Lin} {s : Sta} (h : longC e l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.C, den v L l, den v (X (a + val v b)) p) (denS v L X s) := by
  unfold longC at h
  split at h
  · rename_i l p
    obtain ⟨m, h1, h2⟩ := sw_sound (v := v) l p
    split at h
    · rename_i x s p' hs
      obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      obtain ⟨z, h3, h4⟩ := dec_sound (v := v) hy
      rw [hs] at h1 h2
      show Gos (.C, 5 :: den v L l, 4 :: den v _ p) (.C, y.den v ++ den v L s, 4 :: 6 :: den v _ p')
      rw [h1, h2]
      show Gos (.C, 5 :: (w m ++ (x.den v ++ den v L s)), _) _
      rw [h3, h4]
      exact Gos.trans ⟨_, cross5_go m _ _⟩ ⟨_, back2 z _ _⟩
    · cases h
  · rename_i l
    obtain ⟨m, h1, h2⟩ := sw_sound (v := v) l []
    split at h
    rename_i r x hs
    rw [hs] at h1 h2
    replace h2 : ∀ t q, den v t (x ++ q) = w m ++ den v t q := fun t q => by rw [den_app]; exact h2 _
    have h6 : den v L (.n 6 :: l) = w (m + 1) ++ den v L r := congrArg (6 :: ·) (h1 L)
    rw [h6]
    have e' := fives_eq r
    split at h
    · rename_i i y s d p' hf
      obtain ⟨d', hd, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      obtain ⟨u, h3, h4⟩ := growI_sound (v := v) hd
      rw [hf] at e'
      rw [e', den_ns]
      have h5 : ∀ q, den v L (.n 6 :: .n 6 :: (wr y ++ (x ++ q))) = w (m + 1 + (val v y + 1)) ++ den v L q := fun q => by
        show w 2 ++ den v L (wr y ++ _) = _
        rw [den_wr, h2, w_app, w_app]; congr 2; omega
      simp only [denS]
      rw [h5, den_ns]
      simp only [den]
      rw [h3, h4]
      show Gos (.C, _ ++ (_ ++ (List.replicate (2 * val v y + 2) 5 ++ _)), _) _
      rw [swap5]
      have ⟨n, h7⟩ := Phases.rounds (val v y + 1) m (List.replicate i 5 ++ den v L s) (u :: den v (X (a + val v b)) p')
      exact ⟨n, h7.of_eq (by simp only [bump, Nat.zero_add, List.tail_cons]; rfl) rfl rfl⟩
    · rename_i p' _ _ i s hf _
      obtain ⟨p'', hp, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      rw [hf] at e'
      rw [e', den_ns]
      simp only [denS]
      rw [bumpI_sound v (fun h => he h _) hp]
      show Gos _ (.C, 6 :: den v L _, _)
      rw [den_ns, h2, den_ns]
      have h7 := Phases.round m (List.replicate (2 * (i / 2)) 5 ++ (List.replicate (i % 2) 5 ++ den v L s)) (den v (X (a + val v b)) p')
      have h8 := Phases.rounds (i / 2) (m + 1) (List.replicate (i % 2) 5 ++ den v L s) (bump 5 (den v (X (a + val v b)) p'))
      rw [bump_bump, bump_bump] at h8
      refine Gos.of_eq (c := (.C, _ ++ (List.replicate (i + 2) 5 ++ _), _)) (.trans ⟨_, h7.of_eq ?_ rfl rfl⟩ h8) ?_
      · show (S.C, _ ++ 5 :: 5 :: _, _) = _
        rw [← List.append_assoc (List.replicate (2 * (i / 2)) 5), List.replicate_append_replicate, show 2 * (i / 2) + i % 2 = i by omega]
        rfl
      · rw [show 6 :: (List.replicate (i / 2 + 1) 6 ++ (w m ++ (List.replicate (i % 2) 5 ++ den v L s))) =
          w (i / 2 + 1 + 1) ++ (w m ++ (List.replicate (i % 2) 5 ++ den v L s)) from rfl, w_app]
        congr 3
        congr 1; omega
    · split at h
      · rename_i y s _ _
        obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨p'', hp, h⟩ := Option.map_eq_some_iff.1 h
        cases h; refine ⟨rfl, ?_⟩
        obtain ⟨z, h3, h4⟩ := dec_sound (v := v) hy
        simp only [denS]
        show Gos (.C, _ ++ (y.den v ++ den v L s), _) (.C, y'.den v ++ den v L s, 4 :: den v _ _)
        rw [h2]
        show Gos _ (.C, _, 4 :: (w m ++ 0 :: 0 :: den v _ p''))
        rw [h3, h4, bumpI_sound v (fun h => he h _) hp]
        exact ⟨_, back m z _ _⟩
      · cases h
  · cases h

theorem dot12 : ∀ (t : Lin) (i : Nat), t.all (· % 12 == 0) = true → 5 * dot v i t = 12 * dot v i (t.map (5 * · / 12))
  | [], _, _ => rfl
  | a :: t, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, dot, Nat.mul_add, dot12 t (i + 1) h.2]
    have : 5 * a = 12 * (5 * a / 12) := by omega
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← this]

theorem val12 (t : Lin) (h : t.all (· % 12 == 0) = true) : 5 * val v t = 12 * val v (t.map (5 * · / 12)) := dot12 t 0 h

theorem stepC_sound (he : e = false → ∀ n, X n = []) {l p : List It} {a : Nat} {b : Lin} {s : Sta} (ho : o = false → L = []) (h : stepC o e l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.C, den v L l, den v (X (a + val v b)) p) (denS v L X s) := by
  unfold stepC at h
  split at h
  · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound v (fun h => he h _) hp]; exact one_gos rfl
  · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound v (fun h => he h _) hp]; exact one_gos rfl
  · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS, den, It.den]; rw [bumpI_sound v (fun h => he h _) hp, bumpI_sound v ho hs]; exact one_gos rfl
  · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS, den, It.den]; rw [bumpI_sound v (fun h => he h _) hp, bumpI_sound v ho hs]; exact one_gos rfl
  · have five : ∀ {s p : List It} {s_1 : Sta}, ((bumpI e 2 p).bind fun p' => (bumpI o 1 s).map fun s' =>
        ((.E, s', .n 0 :: .n 0 :: .n 0 :: p', a, b) : Sta)) = some s_1 →
        s_1.2.2.2 = (a, b) ∧ Gos (.C, den v L (.n 5 :: s), den v (X (a + val v b)) p) (denS v L X s_1) := by
      intro s p s_1 h
      obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound v (fun h => he h _) hp, bumpI_sound v ho hs]; exact one_gos rfl
    split at h
    · split at h
      · rename_i hx
        cases h
        exact ⟨rfl, (row_go hx _ _ _).of_eq (by
          show _ = (S.C, _, 4 :: den v _ (push _ _))
          rw [den_push]; rfl)⟩
      · exact five h
    · exact five h
  · have six : ∀ {s p : List It} {s_1 : Sta}, ((bumpI e 1 p).bind fun p' => (bumpI o 1 s).map fun s' =>
        ((.E, s', .n 0 :: .n 0 :: .n 0 :: .n 0 :: .n 0 :: p', a, b) : Sta)) = some s_1 →
        s_1.2.2.2 = (a, b) ∧ Gos (.C, den v L (.n 6 :: s), den v (X (a + val v b)) p) (denS v L X s_1) := by
      intro s p s_1 h
      obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound v (fun h => he h _) hp, bumpI_sound v ho hs]; exact one_gos rfl
    split at h
    · split at h
      · rename_i x m s' hx
        obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
        cases h; refine ⟨rfl, ?_⟩
        simp only [denS, den]
        rw [bumpI_sound v (fun h => he h _) hp, den_isW v hx]
        exact ⟨_, back (x.many v) m _ _⟩
      · exact six h
    · exact six h
  · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS, den, It.den]; rw [bumpI_sound v (fun h => he h _) hp]; exact one_gos rfl
  · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    show Gos _ (.C, _, 4 :: den v _ (norm _))
    rw [den_norm, den_fr, bumpI_sound v (fun h => he h _) hp]
    exact cut_go _ _ _ _
  · split at h
    · rename_i u t c s hc
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      show Gos (.C, (u * v 3 + 5 * val v t + c) :: den v L s, _) (.C, ((c - 1) % 6 + 1) :: den v L s, 4 :: den v _ (ns _ 5 ++ norm _))
      rw [den_ns, den_norm, den_fr, bumpI_sound v (fun h => he h _) hp, val_add, val_mul, val_var, ← List.append_assoc,
        List.replicate_append_replicate]
      have e := val12 (v := v) t h2
      have e' : u * v 3 = 12 * (u / 12 * v 3) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)]
      have h := crossC_go ((c - 1) % 6) (den v L s) ((c - 19) / 6 + (2 * (u / 12 * v 3 + val v (t.map (5 * · / 12))) + 2)) (den v (X (a + val v b)) p)
      refine ⟨_, h.of_eq ?_ rfl rfl⟩
      rw [show (c - 1) % 6 + 1 + 6 * ((c - 19) / 6 + (2 * (u / 12 * v 3 + val v (t.map (5 * · / 12))) + 2) + 1) = u * v 3 + 5 * val v t + c by
        rw [e, e']; omega]
    · cases h
  · cases h

theorem stepE_sound (he : e = false → ∀ n, X n = []) {l p : List It} {a : Nat} {b : Lin} {s : Sta} (ho : o = false → L = []) (h : stepE o e l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.E, den v L l, den v (X (a + val v b)) p) (denS v L X s) := by
  unfold stepE at h
  split at h
  · split at h
    · cases h
    · rename_i hb; cases h; rw [ho (by simpa using hb)]; exact ⟨rfl, one_gos rfl⟩
  · obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound v ho hs]; exact one_gos rfl
  · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound v (fun h => he h _) hp, bumpI_sound v ho hs]; exact one_gos rfl
  · obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound v ho hs]; exact one_gos rfl
  · cases h; exact ⟨rfl, one_gos rfl⟩
  · cases h; exact ⟨rfl, one_gos rfl⟩
  · cases h; exact ⟨rfl, one_gos rfl⟩
  · cases h

theorem full_sound {s s' : Sta} (h : full s = some s') : denS v L X s' = denS v L X s ∧ s'.cnt v = s.cnt v := by
  simp only [full, SymRun.strict_eq] at h
  cases h
  exact ⟨by simp only [denS, den_norm], rfl⟩


theorem getD_sound (s : Sta) : denS v L X ((full s).getD s) = denS v L X s ∧ ((full s).getD s).cnt v = s.cnt v := by
  cases h : full s with
  | none => exact ⟨rfl, rfl⟩
  | some s' => exact full_sound h

theorem ask_no {s s' : Sta} : ask s ≠ .ok s' := by
  unfold ask
  split
  · split
    · exact fun h => nomatch h
    · split <;> exact fun h => nomatch h
  · split <;> exact fun h => nomatch h

theorem orAsk_ok {s s' : Sta} {o : Option Sta} (h : orAsk s o = .ok s') : o = some s' := by
  cases o with
  | none => exact absurd h ask_no
  | some a => cases h; rfl

theorem stp_sound (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) {s s' : Sta} (h : stp e s = .ok s') :
    s.cnt v ≤ s'.cnt v ∧ (s'.cnt v ≤ M → Gos (denS v [] X s) (denS v [] X s')) := by
  obtain ⟨q, l, p, a, b⟩ := s
  simp only [stp] at h
  simp only [denS]
  cases q
  · simp only at h
    split at h
    · rename_i s0 h0
      cases h
      obtain ⟨e1, e2⟩ := getD_sound (v := v) (L := []) (X := X) s0
      show _ ∧ (_ → Gos _ (denS v [] X _))
      rw [e1, e2]; exact loopA_sound hX h0
    · cases h
    · split at h
      · rename_i s0 h0
        cases h
        have ⟨h1, h2⟩ := longA_sound (v := v) (L := []) (X := X) h0
        exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
      · exact stepA_sound hX he (fun _ => rfl) (orAsk_ok h)
  · simp only at h
    split at h
    · rename_i s0 h0
      cases h
      obtain ⟨e1, e2⟩ := getD_sound (v := v) (L := []) (X := X) s0
      have ⟨h1, h2⟩ := longC_sound (v := v) (L := []) (X := X) he h0
      show _ ∧ (_ → Gos _ (denS v [] X _))
      rw [e1, e2]
      exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
    · have ⟨h1, h2⟩ := stepC_sound (v := v) (X := X) he (fun _ => rfl) (orAsk_ok h)
      exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
  · have ⟨h1, h2⟩ := stepE_sound (v := v) (X := X) he (fun _ => rfl) (orAsk_ok h)
    exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩

/-! ## Every question has an answer for every size -/

/-- `v'` are the new sizes: `t + c` stands for the variable x. -/
def New (v v' : Env) (x : Nat) (t : Lin) (c : Nat) : Prop := (∀ i, i ≠ x → v i = v' i) ∧ v x = val v' t + c

theorem dot_drop (v : Env) : ∀ (s : Lin) (x i : Nat), dot v i s = dot v i (drop s x) + coef s x * v (x + i)
  | [], x, i => by simp only [dot, drop, coef, Nat.zero_mul]
  | a :: s, 0, i => by simp only [dot, drop, coef, Nat.zero_mul, Nat.zero_add]; omega
  | a :: s, x + 1, i => by
    simp only [dot, drop, coef, dot_drop v s x (i + 1), show x + 1 + i = x + (i + 1) by omega]; omega

theorem dot_same {v v' : Env} {x : Nat} (h : ∀ i, i ≠ x → v i = v' i) : ∀ (s : Lin) (y i : Nat), y + i = x →
    dot v i (drop s y) = dot v' i (drop s y)
  | [], _, _, _ => rfl
  | a :: s, 0, i, hx => by
    have : ∀ (s : Lin) (j : Nat), x < j → dot v j s = dot v' j s := by
      intro s
      induction s with
      | nil => intros; rfl
      | cons a s ih => intro j hj; simp only [dot, h j (by omega), ih (j + 1) (by omega)]
    simp only [drop, dot, Nat.zero_mul, this s (i + 1) (by omega)]
  | a :: s, y + 1, i, hx => by
    simp only [drop, dot, h i (by omega), dot_same h s y (i + 1) (by omega)]

theorem val_put {v v' : Env} {x c : Nat} {t : Lin} (h : New v v' x t c) (s : Lin) :
    val v s = val v' (put x t s) + coef s x * c := by
  have h1 := dot_drop v s x 0
  have h2 := dot_same h.1 s x 0 rfl
  rw [Nat.add_zero, h2, h.2] at h1
  unfold put
  split
  · rename_i h0
    rw [beq_iff_eq] at h0
    have h3 := dot_drop v' s x 0
    rw [h0, Nat.zero_mul] at h1 h3 ⊢
    exact h1.trans h3.symm
  · rw [val_add, val_mul]
    exact h1.trans (by rw [Nat.mul_add]; simp only [val]; omega)

theorem val_noX {v v' : Env} {x : Nat} (h : ∀ i, i ≠ x → v i = v' i) {s : Lin} (h0 : coef s x = 0) : val v s = val v' s := by
  have h1 := dot_drop v s x 0
  have h2 := dot_same h s x 0 rfl
  have h3 := dot_drop v' s x 0
  rw [h0, Nat.zero_mul] at h1 h3
  exact h1.trans (h2.symm ▸ h3.symm)

theorem w_app' (a b : Nat) (t : List Nat) : List.replicate a 6 ++ (w b ++ t) = w (b + a) ++ t := w_app a b t

theorem putI_sound {v v' : Env} {x c : Nat} {t : Lin} (hn : New v v' x t c) {a : It} {l : List It} (h : putI x t c a = some l)
    (m : List Nat) : a.den v ++ m = den v' m l := by
  unfold putI at h
  split at h
  · cases h; rfl
  · rename_i s
    cases h
    rw [den_ns, show wr (put x t s) = wr (put x t s) ++ [] by simp, den_wr, w_app']
    simp only [It.den, val_put hn s]; rfl
  · rename_i s
    cases h
    rw [den_ns, show fr (put x t s) = fr (put x t s) ++ [] by simp, den_fr, ← List.append_assoc, List.replicate_append_replicate]
    simp only [It.den, val_put hn s]
    show _ = _ ++ m
    congr 2; omega
  · rename_i s a
    cases h
    simp only [den, It.den, val_put hn s]
    congr 2; omega
  · rename_i u s a
    split at h
    · rename_i hu
      cases h
      have : u * v 3 = u * v' 3 := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hu
        rcases hu with rfl | hu
        · simp only [Nat.zero_mul]
        · rw [hn.1 3 (fun h => hu h.symm)]
      simp only [den, It.den, val_put hn s, this]
      congr 2; omega
    · rename_i hu
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hu
      obtain ⟨_, rfl⟩ := hu
      have h3 := hn.2
      split at h
      · cases h
        have : u * v 3 = u * c := by rw [h3]; simp only [val, dot, Nat.zero_add]
        simp only [den, It.den, val_put hn s, this]
        congr 2; omega
      · rename_i k
        cases h
        have : u * v 3 = u * k * v' 3 + u * c := by
          rw [h3]; simp only [val, dot, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_add, Nat.mul_assoc]
        simp only [den, It.den, val_put hn s, this]
        congr 2; omega
      · cases h

theorem putL_sound {v v' : Env} {x c : Nat} {t : Lin} (hn : New v v' x t c) (m : List Nat) : ∀ {a l : List It},
    putL x t c a = some l → den v m a = den v' m l
  | [], _, h => by cases h; rfl
  | a :: s, _, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rw [den_app, ← putI_sound hn ha, ← putL_sound hn m hs]; rfl

theorem putS_sound {v v' : Env} {x c : Nat} {t : Lin} (hn : New v v' x t c) {s s' : Sta} (h : putS x t c s = some s') :
    denS v L X s = denS v' L X s' ∧ s.cnt v = s'.cnt v' := by
  obtain ⟨q, l, p, a, b⟩ := s
  obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have e : a + val v b = a + coef b x * c + val v' (put x t b) := by rw [val_put hn b]; omega
  refine ⟨?_, e⟩
  simp only [denS, den_norm, e]
  rw [putL_sound hn _ hl, putL_sound hn _ hp]

theorem cases_sound {q : Sp} {cs : List (Nat × Lin × Nat)} (h : cases q = some cs) (v : Env) :
    ∃ z ∈ cs, ∃ v', New v v' z.1 z.2.1 z.2.2 := by
  unfold cases at h
  split at h
  · rename_i x
    cases h
    by_cases h0 : v x = 0
    · exact ⟨_, .head _, v, fun _ _ => rfl, h0⟩
    · refine ⟨_, .tail _ (.head _), fun i => if i = x then v x - 1 else v i, fun i hi => (ite_eq_right hi).symm, ?_⟩
      simp only [val_var, ite_true]; omega
  · rename_i x m
    split at h
    · cases h
    · rename_i hm
      rw [beq_iff_eq] at hm
      cases h
      refine ⟨_, List.mem_map.2 ⟨v x % m, List.mem_range.2 (Nat.mod_lt _ (by omega)), rfl⟩,
        fun i => if i = x then v x / m else v i, fun i hi => (ite_eq_right hi).symm, ?_⟩
      simp only [val_mul, val_var, ite_true]
      exact (Nat.div_add_mod _ _).symm
  · rename_i x y
    split at h
    · cases h
    · rename_i hxy
      rw [beq_iff_eq] at hxy
      cases h
      by_cases hv : v x ≤ v y
      · refine ⟨_, .head _, fun i => if i = y then v y - v x else v i, fun i hi => (ite_eq_right hi).symm, ?_⟩
        simp only [val_add, val_var, ite_true, ite_eq_right hxy]; omega
      · refine ⟨_, .tail _ (.head _), fun i => if i = x then v x - v y - 1 else v i, fun i hi => (ite_eq_right hi).symm, ?_⟩
        simp only [val_add, val_var, ite_true, ite_eq_right (Ne.symm hxy)]; omega
  · cases h

theorem den_noY {v v' : Env} (h : ∀ i, i ≠ 3 → v i = v' i) (m : List Nat) : ∀ {l : List It}, l.all It.noY = true → den v m l = den v' m l
  | [], _ => rfl
  | a :: l, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have e : a.den v = a.den v' := by
      cases a with
      | n c => rfl
      | W t => have := hl.1; simp only [It.noY, beq_iff_eq] at this; simp only [It.den, val_noX h this]
      | F t => have := hl.1; simp only [It.noY, beq_iff_eq] at this; simp only [It.den, val_noX h this]
      | B t c => have := hl.1; simp only [It.noY, beq_iff_eq] at this; simp only [It.den, val_noX h this]
      | L u t c =>
        have := hl.1
        simp only [It.noY, Bool.and_eq_true, beq_iff_eq] at this
        simp only [It.den, val_noX h this.2, this.1, Nat.zero_mul]
    simp only [den, e, den_noY h m hl.2]

theorem split_sound (q : Sp) (s : Sta) (v : Env) :
    ∃ o ∈ split q s, ∀ s', o = some s' → ∃ v', denS v L X s = denS v' L X s' ∧ s.cnt v = s'.cnt v' := by
  unfold split
  split
  · rename_i t c l p a b
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      refine ⟨_, .head _, fun s' hs => ?_⟩
      cases hs
      have hv : ∀ i, i ≠ 3 → v i = (fun i => if i = 3 then v 3 + 5 * val v t else v i) i := fun i hi => (ite_eq_right hi).symm
      have eb := val_noX hv h2
      refine ⟨_, ?_, congrArg (a + ·) eb⟩
      simp only [denS, eb, den_noY hv _ h4]
      show (S.C, _ :: den v L l, _) = (S.C, _ :: den _ L l, _)
      rw [den_noY hv _ h3]
      congr 3
      simp only [ite_true, val, dot]; omega
    · exact ⟨none, .head _, fun _ h => nomatch h⟩
  · split
    · rename_i cs hc
      obtain ⟨z, hz, v', hn⟩ := cases_sound hc v
      exact ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, fun s' hs => ⟨v', putS_sound hn hs⟩⟩
    · exact ⟨none, .head _, fun _ h => nomatch h⟩

theorem every_sound {g : Sta → Option (List (List It × Nat × Lin))} : ∀ {l : List (Option Sta)} {r : List (List It × Nat × Lin)},
    every g l = some r → ∀ o ∈ l, ∃ s r', o = some s ∧ g s = some r' ∧ ∀ x ∈ r', x ∈ r
  | [], _, _, _, h => nomatch h
  | none :: _, _, h, _, _ => nomatch h
  | some s :: l, r, h, o, ho => by
    unfold every at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨r2, h2, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      cases ho with
      | head => exact ⟨s, r1, rfl, h1, fun _ hx => List.mem_append_left _ hx⟩
      | tail _ ho =>
        obtain ⟨s', r', h3, h4, h5⟩ := every_sound h2 o ho
        exact ⟨s', r', h3, h4, fun x hx => List.mem_append_right _ (h5 x hx)⟩

theorem atHome_sound {s : Sta} {p : List It} {a : Nat} {b : Lin} (h : atHome s = some (p, a, b)) :
    s.cnt v = a + val v b ∧ denS v [] X s = home (den v (X (a + val v b)) p) := by
  unfold atHome at h
  split at h
  · cases h; refine ⟨rfl, ?_⟩
    rw [den_norm]; rfl
  · cases h

theorem tree_sound (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) : ∀ (f : Nat) {s : Sta} {r : List (List It × Nat × Lin)},
    tree e f s = some r → ∀ v : Env, ∃ z ∈ r, ∃ v' : Env, s.cnt v ≤ z.2.1 + val v' z.2.2 ∧
      (z.2.1 + val v' z.2.2 ≤ M → Gos (denS v [] X s) (home (den v' (X (z.2.1 + val v' z.2.2)) z.1)))
  | 0, _, _, h, _ => by cases h
  | f + 1, s, r, h, v => by
    unfold tree at h
    split at h
    · cases h
    · rename_i q _
      obtain ⟨o, ho, h1⟩ := split_sound (L := []) (X := X) q s v
      obtain ⟨s', r', rfl, h2, h3⟩ := every_sound h o ho
      obtain ⟨v', h4, h5⟩ := h1 s' rfl
      obtain ⟨z, hz, v2, h6, h7⟩ := tree_sound hX he f h2 v'
      rw [h4, h5]
      exact ⟨z, h3 z hz, v2, h6, h7⟩
    · rename_i s' h1
      have ⟨h2, h3⟩ := stp_sound (v := v) hX he h1
      split at h
      · rename_i z hz
        cases h
        have ⟨h4, h5⟩ := atHome_sound (v := v) (X := X) hz
        rw [h4] at h2 h3; rw [h5] at h3
        exact ⟨z, .head _, v, h2, h3⟩
      · obtain ⟨z, hz, v2, h6, h7⟩ := tree_sound hX he f h v
        exact ⟨z, hz, v2, Nat.le_trans h2 h6, fun hM => (h3 (Nat.le_trans h6 hM)).trans (h7 hM)⟩

/-- **One evaluation gives all next visits**, for all sizes and every list `X` that allows the passes. -/
theorem next_visit (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) {f : Nat} {l : List It} {r : List (List It × Nat × Lin)}
    (h : play e f l = some r) (v : Env) : ∃ z ∈ r, ∃ v' : Env,
      z.2.1 + val v' z.2.2 ≤ M → Gos (home (den v (X 0) l)) (home (den v' (X (z.2.1 + val v' z.2.2)) z.1)) := by
  obtain ⟨z, hz, v', _, h2⟩ := tree_sound hX he f h v
  exact ⟨z, hz, v', h2⟩

/-! ## The rows of a kind of junk -/

/-- The front list: nothing, or at least three words, one or two separators and 0, 1 or 2 words. -/
def front (n : Nat) : List It :=
  if n = 0 then [] else ns 3 6 ++ .W (var 4) :: ((if n ≤ 3 then [.n 4] else [.n 4, .n 4]) ++ ns ((n - 1) % 3) 6)

/-- The list at the start of a phase: row m has the front list `m / 12`, and N = 12 j + 18 + m % 12. -/
def start (m : Nat) (J : List It) : List It := front (m / 12) ++ .n 0 :: .n 0 :: .B (var 0) (m % 12) :: J

/-- All rows of the kinds of junk except those left out. -/
def closes (t : List (Bool × List It × List Nat)) : Bool :=
  t.all fun k => (List.range 84).all fun m => k.2.2.contains m || (play k.1 100000 (start m k.2.1)).isSome

/-- The next visit in every row of a checked table: for all sizes `v` there are a list `l`, sizes `v'` and a number `c` of
passes, and the visit follows when the list `X` further right allows c passes. -/
theorem visit {t : List (Bool × List It × List Nat)} (ht : closes t = true) {k : Bool × List It × List Nat} (hk : k ∈ t)
    {m : Nat} (hm : m < 84) (hb : m ∉ k.2.2) {X : Nat → List Nat} {M : Nat} (hX : k.1 = true → Far X M)
    (he : k.1 = false → ∀ n, X n = []) (v : Env) :
    ∃ (l : List It) (v' : Env) (c : Nat), c ≤ M → Gos (home (den v (X 0) (start m k.2.1))) (home (den v' (X c) l)) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 ht k hk) m (List.mem_range.2 hm)
  simp only [Bool.or_eq_true, List.contains_iff_mem, hb, false_or] at h
  have ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  have ⟨z, _, v', hz⟩ := next_visit hX he hr v
  exact ⟨z.1, v', _, hz⟩

end H39050.Cases
