import Phases

/-!
# The endings of the phases, for any list behind

What stands far to the right only counts the passes of the head: `Far X M` says that a pass over `X n` leaves `X (n + 1)`
behind, for n < M.  Every list of words with separators is such a list (`far_lev`).  So an ending is a calculation on the
few numbers to the left of it.  `stp` makes one move of it on lists with blocks `B`, `N` and rows `W`, `F` whose size
depends on variables (`Env`), and `stp_sound` proves each move for all of them and all `X`.  `ending` turns one evaluation
into a theorem from one visit of the left end to the next.  `EndTable.lean` has the evaluations.
-/

namespace H39050.Endings

open TM Lists Fast Phases

/-- What a pass does to a list on the right. -/
def Far (X : Nat → List Nat) (M : Nat) : Prop :=
  ∀ n < M, ∀ (y : Nat) (l : List Nat), Gos (.A, 1 :: (y + 2) :: l, X n) (.C, (y + 1) :: l, 4 :: X (n + 1))

/-- Words with any separators, C of them at the far end, and any list r behind. -/
theorem far_lev (s : List (Nat × Nat)) (C : Nat) (r : List Nat) : Far (fun n => lev s (C - n) (bump (5 * n) r)) C := by
  intro n hn y l
  have h := pass s (C - (n + 1)) y l (bump (5 * n) r)
  rw [bump_bump, show C - (n + 1) + 1 = C - n by omega, show 5 + 5 * n = 5 * (n + 1) by omega] at h
  exact h

/-- The variables: `j` for the block that is rebuilt, `k` and `c` for words, `i` for pieces in the junk, `y` for a number. -/
structure Env where
  j : Nat
  k : Nat
  c : Nat
  i : Nat
  y : Nat

/-- `j` or `i`. -/
def Env.var (v : Env) : Bool → Nat
  | false => v.j
  | true => v.i

/-- Rows of words: `k`, `c`, `2 j` or `2 i`, `j` or `i` of them. -/
inductive Rw where
  | k | c | d (b : Bool) | h (b : Bool)
  deriving DecidableEq, Repr

def Rw.den (v : Env) : Rw → Nat
  | .k => v.k
  | .c => v.c
  | .d b => 2 * v.var b
  | .h b => v.var b

/-- One entry: a number; `6 (2 j + 3) + c`; `u y + 5 (p j + q i) + c`; a row of words; the pieces `5^(2 j + 2)` or `5^(2 i + 2)`. -/
inductive It where
  | n (c : Nat) | B (c : Nat) | L (u p q c : Nat) | W (r : Rw) | F (b : Bool)
  deriving DecidableEq, Repr

variable (v : Env)

def It.den : It → List Nat
  | .n c => [c]
  | .B c => [6 * (2 * v.j + 3) + c]
  | .L u p q c => [u * v.y + 5 * (p * v.j + q * v.i) + c]
  | .W r => w (r.den v)
  | .F b => List.replicate (2 * v.var b + 2) 5

def den (t : List Nat) : List It → List Nat
  | [] => t
  | a :: s => a.den v ++ den t s

/-- A row of words. -/
def It.isW : It → Bool
  | .W _ => true | _ => false

/-- How many. -/
def It.many : It → Nat
  | .W r => r.den v | _ => 0

theorem den_isW {a : It} (h : a.isW = true) : a.den v = w (a.many v) := by cases a <;> first | rfl | cases h

theorem comm_rep (n a : Nat) (l : List Nat) : List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  rw [rep_snoc]; rfl

/-- Entries that are carried to the left as they are. -/
def It.moves : It → Bool
  | .n _ => false | .L _ _ _ 0 => false | _ => true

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
  | .B a :: s => some (.B (c + a) :: s)
  | .L u p q a :: s => some (.L u p q (c + a) :: s)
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

/-- State, left, right in front of `X`, and the passes made: `a + b j`. -/
abbrev Sta := S × List It × List It × Nat × Nat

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
  | .B _ :: _ | .L _ _ _ _ :: _ | .W _ :: _ | .F _ :: _ => rfl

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

/-- The number `5 b` larger. -/
def growI (b : Bool) : It → Option It
  | .n c => some (.L 0 (if b then 0 else 1) (if b then 1 else 0) (c + 5))
  | .L u p q c => some (.L u (if b then p else p + 1) (if b then q + 1 else q) (c + 5))
  | _ => none

/-- Words, then two empty blocks and a number. -/
def toNum : List It → Option (List It × It × List It)
  | .n 6 :: s => (toNum s).map fun x => (.n 6 :: x.1, x.2)
  | .W r :: s => (toNum s).map fun x => (.W r :: x.1, x.2)
  | .n 0 :: .n 0 :: d :: s => some ([], d, s)
  | _ => none

/-- All rounds over the pieces in front of a block of words: each takes a word there and makes two. -/
def loopW (b : Bool) (p : List It) : Option (List It) :=
  match p with
  | .n 6 :: p' => (toNum p').bind fun x => (growI b x.2.1).map fun d => .W (.h b) :: .n 6 :: .n 6 :: (x.1 ++ .n 0 :: .n 0 :: d :: x.2.2)
  | _ => none

/-- All rounds over the pieces at once, over a block of words, or else over words and separators in front of `X`: `j + 1`
passes turn `2 j + 2` pieces into words. -/
def loopA (e : Bool) (l p : List It) (a b : Nat) : Option Sta :=
  match l with
  | .n 1 :: .n 6 :: l' =>
    match fives l' with
    | (i, .F x :: s) =>
      match loopW x p with
      | some p' => some (.A, .n 1 :: .n 6 :: (ns i 5 ++ s), p', a, b)
      | none => if e && !x && light p then
          some (.A, .n 1 :: .n 6 :: (ns i 5 ++ s), .W (.d false) :: .n 6 :: .n 6 :: p, a + 1, b + 1) else none
    | _ => none
  | _ => none

def stepA (o e : Bool) (l p : List It) (a b : Nat) : Option Sta :=
  match p with
  | [] => if e = false then (bumpI o 1 l).map fun l' => (.C, l', [.n 1], a, b) else
    match l with
    | .n 1 :: .n (c + 2) :: s => some (.C, .n (c + 1) :: s, [.n 4], a + 1, b)
    | .n 1 :: .B (c + 1) :: s => some (.C, .B c :: s, [.n 4], a + 1, b)
    | .n 1 :: .L u p q (c + 2) :: s => some (.C, .L u p q (c + 1) :: s, [.n 4], a + 1, b)
    | _ => none
  | .n (c + 1) :: p' => (bumpI o c l).map fun l' => (.A, .n 1 :: l', p', a, b)
  | .n 0 :: .n 0 :: p' => (bumpI o 1 l).bind fun l' => (bumpI e 1 p').map fun p'' => (.C, l', p'', a, b)
  | .n 0 :: .n (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .n c :: p', a, b)
  | .n 0 :: .B (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .B c :: p', a, b)
  | .n 0 :: .L u p q (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .L u p q c :: p', a, b)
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
def longA (l p : List It) (a b : Nat) : Option Sta :=
  match l, p with
  | _, [] => none
  | _, .n 0 :: _ => none
  | .n 1 :: l, p => match carry l p with
    | (l, p) => some (.A, .n 1 :: l, p, a, b)
  | _, _ => none

/-- One less, for a number of at least two. -/
def dec : It → Option It
  | .n (m + 2) => some (.n (m + 1))
  | .B (m + 1) => some (.B m)
  | .L u p q (m + 2) => some (.L u p q (m + 1))
  | _ => none

/-- Coming back over words: to the next number, or, with pieces behind them, all rounds at once, `2 j + 2` or an explicit
number of pieces: they become words, and the number at the turn grows. -/
def longC (e : Bool) (l p : List It) (a b : Nat) : Option Sta :=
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
        (growI y d).map fun d => (.C, .n 6 :: .n 6 :: (push (.W (.h y)) x ++ (ns i 5 ++ s)), d :: p, a, b)
      | (i + 2, s), p =>
        (bumpI e (5 * (i / 2 + 1)) p).map fun p => (.C, .n 6 :: (ns (i / 2 + 1) 6 ++ (x ++ (ns (i % 2) 5 ++ s))), p, a, b)
      | _, p =>
        match r with
        | y :: s => (dec y).bind fun y => (bumpI e 1 p).map fun p => (.C, y :: s, .n 4 :: (x ++ .n 0 :: .n 0 :: p), a, b)
        | _ => none
  | _, _ => none

def stepC (o e : Bool) (l p : List It) (a b : Nat) : Option Sta :=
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
    | .B (m + 1) :: s => (bumpI e 1 p).map fun p' => (.C, .n (m + 1) :: s, .n 4 :: push (.F false) p', a, b)
    | _ => none

def stepE (o e : Bool) (l p : List It) (a b : Nat) : Option Sta :=
  match l with
  | [] => if o then none else some (.A, [.n 1], p, a, b)
  | .n 0 :: s => (bumpI o 1 s).map fun s' => (.A, s', p, a, b)
  | .n 1 :: s => (bumpI e 1 p).bind fun p' => (bumpI o 1 s).map fun s' => (.A, s', p', a, b)
  | .n 2 :: s => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: p, a, b)
  | .n (m + 3) :: s => some (.A, .n (m + 1) :: s, .n 1 :: p, a, b)
  | .B (m + 3) :: s => some (.A, .B (m + 1) :: s, .n 1 :: p, a, b)
  | .L u i q (m + 3) :: s => some (.A, .L u i q (m + 1) :: s, .n 1 :: p, a, b)
  | _ => none

/-- A long move writes its result out in full. -/
def full (s : Sta) : Option Sta :=
  SymRun.strict (norm s.2.1) fun l => SymRun.strict (norm s.2.2.1) fun p => some (s.1, l, p, s.2.2.2)

/-- One move. -/
def stp (o e : Bool) : Sta → Option Sta
  | (q, l, p, a, b) =>
    match q with
    | .A => match loopA e l p a b with
      | some s => full s
      | none => match longA l p a b with
        | some s => some s
        | none => stepA o e l p a b
    | .C => match longC e l p a b with
      | some s => full s
      | none => stepC o e l p a b
    | .E => stepE o e l p a b

/-! ## Soundness -/

variable {v : Env} {X : Nat → List Nat} {M : Nat} {o e : Bool} {L : List Nat}

def denS (v : Env) (L : List Nat) (X : Nat → List Nat) (s : Sta) : Conf :=
  (s.1, den v L s.2.1, den v (X (s.2.2.2.1 + s.2.2.2.2 * v.j)) s.2.2.1)

/-- The number of passes. -/
def Sta.cnt (v : Env) (s : Sta) : Nat := s.2.2.2.1 + s.2.2.2.2 * v.j

/-- Coming back over one word or four; `z'` is what stands to the left of it. -/
theorem back_low {z z' : Nat} (hz : z = 4 ∨ z = 6) (hz' : z' = 4 ∨ z' = 6) (l s : List Nat) :
    Gos (.C, (z - 1) :: z' :: l, 4 :: s) (.C, (z' - 1) :: l, 4 :: z :: s) := by
  rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
  · exact ⟨_, cross3_go 1 l (4 :: s) (by simp)⟩
  · exact ⟨35, .trans (m := 6) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl)
      (.trans (m := 2) (one_go rfl rfl) (.trans (m := 4) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl)
      (.trans (m := 2) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))))))⟩
  · exact ⟨_, back2 2 l s⟩
  · exact ⟨_, cross5_go 1 l s⟩

/-- A pass takes the list U on the right to V. -/
def Step (U V : List Nat) : Prop := ∀ (y : Nat) (l : List Nat), Gos (.A, 1 :: (y + 2) :: l, U) (.C, (y + 1) :: l, 4 :: V)

theorem Far.step {X : Nat → List Nat} {M n : Nat} (h : Far X M) (hn : n < M) : Step (X n) (X (n + 1)) := h n hn

/-- **Words and separators in front, a word nearest, do not change a pass.** -/
theorem Step.low {U V : List Nat} (h : Step U V) (q : List Nat) (hq : ∀ z ∈ q, z = 4 ∨ z = 6) : Step (6 :: (q ++ U)) (6 :: (q ++ V)) := by
  intro y l
  -- the way back over the reversed list
  have walk : ∀ (r : List Nat) (z : Nat) (s : List Nat), z = 4 ∨ z = 6 → (∀ x ∈ r, x = 4 ∨ x = 6) →
      Gos (.C, (z - 1) :: (r ++ 6 :: (y + 2) :: l), 4 :: s) (.C, (y + 1) :: l, 4 :: 6 :: (r.reverse ++ z :: s)) := by
    intro r
    induction r with
    | nil => intro z s hz _; exact (back_low hz (.inr rfl) _ s).trans ⟨_, back2 y l (z :: s)⟩
    | cons x r ih =>
      intro z s hz hr
      have h2 := ih x (z :: s) (hr x (.head _)) fun _ hx => hr _ (.tail _ hx)
      refine ((back_low hz (hr x (.head _)) _ s).trans h2).of_eq ?_
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  have h1 := carry_go (6 :: q) ((y + 2) :: l) U (by
    intro _ hz; rcases List.mem_cons.1 hz with rfl | hz
    · decide
    · have := hq _ hz; omega)
  refine Gos.trans ⟨_, h1⟩ ?_
  cases hr : q.reverse with
  | nil =>
    rw [List.reverse_eq_nil_iff.1 hr]
    exact (h 4 ((y + 2) :: l)).trans ⟨_, back2 y l V⟩
  | cons z r =>
    have e : q = r.reverse ++ [z] := by rw [← List.reverse_reverse q, hr, List.reverse_cons]
    have hz : ∀ x ∈ z :: r, x = 4 ∨ x = 6 := fun x hx => hq x (List.mem_reverse.1 (hr ▸ hx))
    have h2 := h (z - 2) (r ++ 6 :: (y + 2) :: l)
    have h3 := walk r z V (hz z (.head _)) fun x hx => hz x (.tail _ hx)
    have hz2 : 4 ≤ z := by have := hz z (.head _); omega
    rw [show z - 2 + 2 = z by omega, show z - 2 + 1 = z - 1 by omega] at h2
    rw [List.reverse_cons, hr, List.append_assoc, e]
    refine (h2.trans h3).of_eq ?_
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem Step.words {U V : List Nat} (h : Step U V) : ∀ m : Nat, Step (w m ++ U) (w m ++ V)
  | 0 => h
  | m + 1 => h.low (w m) fun _ hz => .inr (List.eq_of_mem_replicate hz)

/-- All rounds: `i` passes over any list that counts them turn `2 i` pieces into words. -/
theorem loop_go {Y : Nat → List Nat} (hY : Far Y M) (l : List Nat) : ∀ (i n : Nat), n + i ≤ M →
    Gos (.A, 1 :: 6 :: (List.replicate (2 * i) 5 ++ l), Y n) (.A, 1 :: 6 :: l, w (2 * i) ++ Y (n + i))
  | 0, n, _ => Gos.refl _
  | i + 1, n, h => by
    have h1 := loop_go hY (5 :: 5 :: l) i n (by omega)
    rw [rep_snoc, rep_snoc] at h1
    have h2 := (hY.step (n := n + i) (by omega)).words (2 * i) 4 (5 :: 5 :: l)
    have h3 := back2 3 (5 :: l) (w (2 * i) ++ Y (n + i + 1))
    exact h1.trans (h2.trans (.trans ⟨_, h3⟩ (regain 5 l _)))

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
    exact ⟨w (r.den v) ++ q, app6 _ h1, fun t => by rw [List.append_assoc, ← h2 t]; rfl⟩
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

theorem one_gos {c c' : Conf} (h : next c = some c') : Gos c c' := ⟨_, next_go h⟩

theorem tok_go {x : It} (h : x.moves = true) (t : List Nat) (l p : List It) :
    Gos (.A, den v L (.n 1 :: l), den v t (x :: p)) (.A, den v L (.n 1 :: x :: l), den v t p) := by
  have h3 := carry_go (x.den v) (den v L l) (den v t p) (by
    cases x <;> first | (cases h; done) | (intro i hi; simp [It.den, w] at hi; omega; done) | (rename_i u p q c; cases c with
      | zero => cases h
      | succ c => intro i hi; simp only [It.den, List.mem_singleton] at hi; omega))
  rw [show (x.den v).reverse = x.den v by cases x <;> first | (cases h; done) | simp [It.den, w]] at h3
  exact ⟨_, h3⟩

theorem row_go {x : It} (h : x.isW = true) (t : List Nat) (l p : List It) :
    Gos (.C, den v L (.n 5 :: x :: l), den v t (.n 4 :: p)) (.C, den v L (.n 5 :: l), den v t (.n 4 :: x :: p)) := by
  have h1 := cross5_go (x.many v) (den v L l) (den v t p)
  rw [← show x.den v = List.replicate (x.many v) 6 from den_isW v h] at h1
  exact ⟨_, h1⟩

theorem cut_go (m : Nat) (L r : List Nat) :
    Gos (.C, (6 * (2 * v.j + 3) + (m + 1)) :: L, r) (.C, (m + 1) :: L, 4 :: (List.replicate (2 * v.j + 2) 5 ++ bump 1 r)) := by
  have h := crossC_go m L (2 * v.j + 2) r
  rw [show m + 1 + 6 * (2 * v.j + 2 + 1) = 6 * (2 * v.j + 3) + (m + 1) by omega] at h
  exact ⟨_, h⟩

theorem swap5 (m n : Nat) (L : List Nat) : List.replicate m 5 ++ (List.replicate (2 * n + 2) 5 ++ L) =
    List.replicate (2 * (n + 1)) 5 ++ (List.replicate m 5 ++ L) := by
  rw [← List.append_assoc, ← List.append_assoc, List.replicate_append_replicate, List.replicate_append_replicate, Nat.add_comm]; rfl

theorem growI_sound {b : Bool} {d d' : It} (h : growI b d = some d') :
    ∃ c, d.den v = [c] ∧ d'.den v = [5 * (v.var b + 1) + c] := by
  unfold growI at h
  split at h
  · cases h
    refine ⟨_, rfl, ?_⟩
    cases b <;> simp only [It.den, Env.var, ite_true, ite_false, Bool.false_eq_true] <;> congr 1 <;> omega
  · cases h
    refine ⟨_, rfl, ?_⟩
    cases b <;> simp only [It.den, Env.var, ite_true, ite_false, Bool.false_eq_true, Nat.succ_mul] <;> congr 1 <;> omega
  · cases h

theorem w_app (a b : Nat) (t : List Nat) : w a ++ (w b ++ t) = w (b + a) ++ t := by
  rw [← List.append_assoc, Nat.add_comm]; congr 1; exact List.replicate_append_replicate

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
    refine ⟨c + r.den v, ?_, fun q => ?_⟩
    · rw [← w_app, ← h1]; rfl
    · rw [← w_app, ← h2]; rfl
  | case3 d s => cases h; exact ⟨0, rfl, fun q => rfl⟩
  | case4 => cases h

/-- All rounds in front of a block of words: `i` passes turn `2 i` pieces into words, and there are `i` more at the end. -/
theorem words_go (l r : List Nat) : ∀ (i c d : Nat),
    Gos (.A, 1 :: 6 :: (List.replicate (2 * i) 5 ++ l), w (c + 1) ++ 0 :: 0 :: d :: r)
      (.A, 1 :: 6 :: l, w (c + 1 + i) ++ 0 :: 0 :: (5 * i + d) :: r)
  | 0, c, d => by rw [Nat.mul_zero, Nat.zero_add]; exact Gos.refl _
  | i + 1, c, d => by
    have h1 := pass [] c 4 (5 :: 5 :: (List.replicate (2 * i) 5 ++ l)) (d :: r)
    have h2 := back2 3 (5 :: (List.replicate (2 * i) 5 ++ l)) (lev [] c (bump 5 (d :: r)))
    have h3 := regain 5 (List.replicate (2 * i) 5 ++ l) (6 :: lev [] c (bump 5 (d :: r)))
    have h4 := words_go l r i (c + 1) (5 + d)
    refine ((h1.trans (.trans ⟨_, h2⟩ (h3.trans h4)))).of_eq ?_
    rw [show c + 1 + 1 + i = c + 1 + (i + 1) by omega, show 5 * i + (5 + d) = 5 * (i + 1) + d by omega]

theorem loopW_sound {x : Bool} {p p' : List It} (h : loopW x p = some p') (l t : List Nat) :
    Gos (.A, 1 :: 6 :: (List.replicate (2 * (v.var x + 1)) 5 ++ l), den v t p) (.A, 1 :: 6 :: l, den v t p') := by
  unfold loopW at h
  split at h
  · rename_i p0
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨c, h1, h2⟩ := toNum_sound (v := v) t hz
    obtain ⟨u, h3, h4⟩ := growI_sound (v := v) hd
    have h5 := words_go l (den v t z.2.2) (v.var x + 1) c u
    rw [show den v t (.n 6 :: p0) = w (c + 1) ++ 0 :: 0 :: u :: den v t z.2.2 by
      show 6 :: den v t p0 = _
      rw [h1, h3]; rfl]
    refine h5.of_eq ?_
    show _ = (S.A, _, w (v.var x) ++ 6 :: 6 :: den v t _)
    rw [h2, show ∀ a : List Nat, 6 :: 6 :: (w c ++ a) = w (c + 2) ++ a from fun _ => rfl, w_app,
      show c + 1 + (v.var x + 1) = c + 2 + v.var x by omega]
    show _ = (S.A, _, w _ ++ 0 :: 0 :: (d.den v ++ _))
    rw [h4]; rfl
  · cases h

theorem loopA_sound (hX : e = true → Far X M) {l p : List It} {a b : Nat} {s : Sta} (h : loopA e l p a b = some s) :
    a + b * v.j ≤ s.cnt v ∧ (s.cnt v ≤ M → Gos (.A, den v L l, den v (X (a + b * v.j)) p) (denS v L X s)) := by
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
      show _ ∧ (_ → Gos (.A, 1 :: 6 :: (_ ++ (List.replicate (2 * v.var x + 2) 5 ++ _)), _) _)
      rw [swap5]
      split at h
      · rename_i p' hp
        cases h
        refine ⟨Nat.le_refl _, fun _ => ?_⟩
        simp only [denS]
        rw [e2]
        exact loopW_sound hp _ _
      · split at h
        · rename_i hp
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
          obtain ⟨⟨h1, rfl⟩, h3⟩ := hp
          cases h
          have e3 : a + 1 + (b + 1) * v.j = a + b * v.j + (v.j + 1) := by rw [Nat.succ_mul]; omega
          simp only [Sta.cnt, e3]
          refine ⟨by omega, fun hM => ?_⟩
          have h4 := loop_go (light_far (v := v) h3 (hX h1)) (List.replicate i 5 ++ den v L s0) (v.j + 1) _ hM
          simp only [denS, e3]
          rw [e2]
          refine h4.of_eq ?_
          rw [w, show 2 * (v.j + 1) = 2 * v.j + 2 by omega, ← List.replicate_append_replicate, List.append_assoc]; rfl
        · cases h
    · cases h
  · cases h

theorem farB (hX : Far X M) {n : Nat} (h : n < M) (c : Nat) (l : List Nat) :
    Gos (.A, 1 :: (6 * (2 * v.j + 3) + (c + 1)) :: l, X n) (.C, (6 * (2 * v.j + 3) + c) :: l, 4 :: X (n + 1)) := by
  have := hX n h (6 * (2 * v.j + 2) + c + 5) l
  rwa [show 6 * (2 * v.j + 2) + c + 5 + 2 = 6 * (2 * v.j + 3) + (c + 1) by omega,
    show 6 * (2 * v.j + 2) + c + 5 + 1 = 6 * (2 * v.j + 3) + c by omega] at this

theorem farL (hX : Far X M) {n : Nat} (h : n < M) (d c : Nat) {l : List Nat} :
    Gos (.A, 1 :: (d + (c + 2)) :: l, X n) (.C, (d + (c + 1)) :: l, 4 :: X (n + 1)) := hX n h (d + c) l

theorem stepA_sound (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) {l p : List It} {a b : Nat} {s : Sta} (ho : o = false → L = []) (h : stepA o e l p a b = some s) :
    a + b * v.j ≤ s.cnt v ∧ (s.cnt v ≤ M → Gos (.A, den v L l, den v (X (a + b * v.j)) p) (denS v L X s)) := by
  have e1 : a + 1 + b * v.j = a + b * v.j + 1 := by omega
  have blank : ∀ {p : List It}, e = false → den v (X (a + b * v.j)) p = [] ∨ den v (X (a + b * v.j)) p = [0] →
      ((bumpI o 1 l).map fun l' => ((.C, l', [.n 1], a, b) : Sta)) = some s →
      a + b * v.j ≤ s.cnt v ∧ (s.cnt v ≤ M → Gos (.A, den v L l, den v (X (a + b * v.j)) p) (denS v L X s)) := by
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
      exact ⟨by omega, fun hM => farB hX (by omega) _ _⟩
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
    refine ⟨m + r.den v, fun t => ?_, fun t => ?_⟩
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

theorem longA_sound {l p : List It} {a b : Nat} {s : Sta} (h : longA l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.A, den v L l, den v (X (a + b * v.j)) p) (denS v L X s) := by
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
  · rename_i m
    refine ⟨6 * (2 * v.j + 2) + m + 5, ?_, ?_⟩ <;> simp only [It.den] <;> congr 1 <;> omega
  · exact ⟨_, rfl, rfl⟩

theorem longC_sound (he : e = false → ∀ n, X n = []) {l p : List It} {a b : Nat} {s : Sta} (h : longC e l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.C, den v L l, den v (X (a + b * v.j)) p) (denS v L X s) := by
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
      have h5 : ∀ q, den v L (.n 6 :: .n 6 :: (push (.W (.h y)) x ++ q)) = w (m + 1 + (v.var y + 1)) ++ den v L q := fun q => by
        show 6 :: 6 :: den v L (push _ x ++ q) = _
        rw [den_app, den_push, ← den_app]
        show w 2 ++ (w (v.var y) ++ den v L (x ++ q)) = _
        rw [h2, w_app, w_app]; congr 2; omega
      simp only [denS]
      rw [h5, den_ns]
      simp only [den]
      rw [h3, h4]
      show Gos (.C, _ ++ (_ ++ (List.replicate (2 * v.var y + 2) 5 ++ _)), _) _
      rw [swap5]
      have ⟨n, h7⟩ := Phases.rounds (v.var y + 1) m (List.replicate i 5 ++ den v L s) (u :: den v (X (a + b * v.j)) p')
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
      have h7 := Phases.round m (List.replicate (2 * (i / 2)) 5 ++ (List.replicate (i % 2) 5 ++ den v L s)) (den v (X (a + b * v.j)) p')
      have h8 := Phases.rounds (i / 2) (m + 1) (List.replicate (i % 2) 5 ++ den v L s) (bump 5 (den v (X (a + b * v.j)) p'))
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

theorem stepC_sound (he : e = false → ∀ n, X n = []) {l p : List It} {a b : Nat} {s : Sta} (ho : o = false → L = []) (h : stepC o e l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.C, den v L l, den v (X (a + b * v.j)) p) (denS v L X s) := by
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
        s_1.2.2.2 = (a, b) ∧ Gos (.C, den v L (.n 5 :: s), den v (X (a + b * v.j)) p) (denS v L X s_1) := by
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
        s_1.2.2.2 = (a, b) ∧ Gos (.C, den v L (.n 6 :: s), den v (X (a + b * v.j)) p) (denS v L X s_1) := by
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
    simp only [denS, den, It.den]; rw [den_push]; simp only [den, It.den]; rw [bumpI_sound v (fun h => he h _) hp]
    exact cut_go _ _ _
  · cases h

theorem stepE_sound (he : e = false → ∀ n, X n = []) {l p : List It} {a b : Nat} {s : Sta} (ho : o = false → L = []) (h : stepE o e l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.E, den v L l, den v (X (a + b * v.j)) p) (denS v L X s) := by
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

theorem stp_sound (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) (ho : o = false → L = [])
    {s s' : Sta} (h : stp o e s = some s') :
    s.cnt v ≤ s'.cnt v ∧ (s'.cnt v ≤ M → Gos (denS v L X s) (denS v L X s')) := by
  obtain ⟨q, l, p, a, b⟩ := s
  simp only [stp] at h
  simp only [denS]
  cases q
  · simp only at h
    split at h
    · rename_i s0 h0
      obtain ⟨e1, e2⟩ := full_sound (v := v) (L := L) (X := X) h
      show _ ∧ (_ → Gos _ (denS v L X s'))
      rw [e1, e2]; exact loopA_sound hX h0
    · split at h
      · rename_i s0 h0
        cases h
        have ⟨h1, h2⟩ := longA_sound (v := v) (L := L) (X := X) h0
        exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
      · exact stepA_sound hX he ho h
  · simp only at h
    split at h
    · rename_i s0 h0
      obtain ⟨e1, e2⟩ := full_sound (v := v) (L := L) (X := X) h
      have ⟨h1, h2⟩ := longC_sound (v := v) (L := L) (X := X) he h0
      show _ ∧ (_ → Gos _ (denS v L X s'))
      rw [e1, e2]
      exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
    · have ⟨h1, h2⟩ := stepC_sound (v := v) (X := X) he ho h
      exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
  · have ⟨h1, h2⟩ := stepE_sound (v := v) (X := X) he ho h
    exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩

/-! ## From one visit of the left end to the next -/

/-- What stands behind the fixed prefix when the head is at the left end again. -/
def atHome : Sta → Option (List It × Nat × Nat)
  | (.E, [.n 1], .n 0 :: .n 0 :: .n 0 :: .n 6 :: .n 4 :: .n 5 :: p, a, b) => some (norm p, a, b)
  | _ => none

def go (e : Bool) : Nat → Sta → Option (List It × Nat × Nat)
  | 0, _ => none
  | f + 1, s =>
    match stp false e s with
    | none => none
    | some s' =>
      match atHome s' with
      | some r => some r
      | none => go e f s'

/-- The next visit after the one with the list `l`. -/
def play (e : Bool) (f : Nat) (l : List It) : Option (List It × Nat × Nat) :=
  go e f (.E, [.n 1], .n 0 :: .n 0 :: .n 0 :: .n 6 :: .n 4 :: .n 5 :: l, 0, 0)

theorem atHome_sound {s : Sta} {p : List It} {a b : Nat} (h : atHome s = some (p, a, b)) :
    s.cnt v = a + b * v.j ∧ denS v [] X s = home (den v (X (a + b * v.j)) p) := by
  unfold atHome at h
  split at h
  · cases h; refine ⟨rfl, ?_⟩
    rw [den_norm]; rfl
  · cases h

theorem go_sound (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) {p : List It} {a b : Nat} : ∀ (f : Nat) {s : Sta}, go e f s = some (p, a, b) →
    s.cnt v ≤ a + b * v.j ∧ (a + b * v.j ≤ M → Gos (denS v [] X s) (home (den v (X (a + b * v.j)) p)))
  | 0, _, h => by cases h
  | f + 1, s, h => by
    unfold go at h
    split at h
    · cases h
    · rename_i s' h1
      have ⟨h2, h3⟩ := stp_sound (v := v) hX he (fun _ => rfl) h1
      split at h
      · rename_i r hr
        cases h
        have ⟨h4, h5⟩ := atHome_sound (v := v) (X := X) hr
        rw [h4] at h2 h3; rw [h5] at h3
        exact ⟨h2, h3⟩
      · have ⟨h4, h5⟩ := go_sound hX he f h
        exact ⟨Nat.le_trans h2 h4, fun hM => (h3 (Nat.le_trans h4 hM)).trans (h5 hM)⟩

/-- **An ending is one evaluation**, for all sizes and every list `X` that allows the passes; `e = false`: nothing stands behind. -/
theorem ending (hX : e = true → Far X M) (he : e = false → ∀ n, X n = []) {f : Nat} {l p : List It} {a b : Nat} (h : play e f l = some (p, a, b)) (hM : a + b * v.j ≤ M) :
    Gos (home (den v (X 0) l)) (home (den v (X (a + b * v.j)) p)) := by
  have := (go_sound (v := v) hX he f h).2 hM
  rwa [show denS v [] X _ = home (den v (X 0) l) by simp only [denS, Nat.zero_mul]; rfl] at this

end H39050.Endings
