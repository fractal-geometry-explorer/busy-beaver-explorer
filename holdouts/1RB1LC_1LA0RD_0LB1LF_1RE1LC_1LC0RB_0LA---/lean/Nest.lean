import Stage

/-! # The whole table 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA--- as a stack of 3/2 counters

`Stage.lean` leaves the visits to the word right of the head as finite objects that have to be computed.  This file gives them
for all words of the ladder at once.  Right of the head stands `0 1^M w(L)`, where `L` is a list of numbers:

    w([]) = blank,    w(N :: L) = 1 0 1^N w(L)

so the words of the ladder 1, 1011, 10 (111)^k 11, 10 (111)^k 11011 are `1 w([])`, `w([2])`, `w([3k + 2])`, `w([3k + 1, 2])`.
When the head goes into such a word it builds blocks `001` there by the same rules as in the main block, in front of a junction
where it entered.  So left of the head stands a stack of levels: `n` blocks in front of a junction of one of three forms (`J`),
behind it the next level, and at last the main block with the left end.

`rule` is the list of rules, and `rule_ok` proves every one of them for all lengths:

    0 1^M, M >= 2          a block more on this level, M - 2, and a trip to the end of the level and back (`trip`)
    0 1 w(N :: L)          a block more, M = N, L
    0 w(N :: L)            a new level with no blocks, M = N, L
    0 blank, 0 1 blank     the blocks of the level become 1s (`cv`): the new word is 1^(3n + 1) or 1^(3n) w([2]), and by the form
                           of the junction it is given back to the level behind as w(3n + q + 1 :: L) (form `z`), or the level
                           behind becomes 1s as well (form `t`), or the level starts again (form `o`)

A trip to a junction changes its form, z, o, t, z, ..., and going from o to t takes a block of the level behind.  The rules have
no answer only when that level has no block, or when the main block has fewer than 3 (`rule` is `none`).

`not_halts_of_rules`: if the rules always have an answer, the machine never halts.  All proofs are by the kernel. -/

namespace H65944

open TM

/-- The form of a junction. -/
inductive J where
  | z | o | t
  deriving DecidableEq, Repr

/-- The junction, read leftwards, in front of the tape `T`. -/
def jn : J → Tape → Tape
  | .z, T => cons false (cons true T)
  | .o, T => cons false T
  | .t, T => cons false (cons true (cons true T))

/-- What is left of the head: the levels, innermost first, then the main block of `m` blocks and the left end `e`. -/
structure Lft where
  ls : List (Nat × J)
  m : Nat
  e : Bool
  deriving DecidableEq, Repr

def lev (m : Nat) (e : Bool) : List (Nat × J) → Tape
  | [] => blk m (tl e)
  | (n, j) :: ls => blk n (jn j (lev m e ls))

def Lft.tape (l : Lft) : Tape := lev l.m l.e l.ls

/-- One block more on the innermost level. -/
def Lft.add (l : Lft) : Lft :=
  match l with
  | ⟨[], m, e⟩ => ⟨[], m + 1, e⟩
  | ⟨(n, j) :: ls, m, e⟩ => ⟨(n + 1, j) :: ls, m, e⟩

/-- One block less on the innermost level. -/
def Lft.take (l : Lft) : Option Lft :=
  match l with
  | ⟨[], m + 1, e⟩ => some ⟨[], m, e⟩
  | ⟨(n + 1, j) :: ls, m, e⟩ => some ⟨(n, j) :: ls, m, e⟩
  | _ => none

/-- A level in front of `l`. -/
def Lft.push (l : Lft) (n : Nat) (j : J) : Lft := ⟨(n, j) :: l.ls, l.m, l.e⟩

/-- What the trip to the end of the innermost level and back does. -/
def Lft.trip (l : Lft) : Option Lft :=
  match l with
  | ⟨[], m, e⟩ => some ⟨[], m, !e⟩
  | ⟨(n, .z) :: ls, m, e⟩ => some ⟨(n, .o) :: ls, m, e⟩
  | ⟨(n, .t) :: ls, m, e⟩ => some ⟨(n, .z) :: ls, m, e⟩
  | ⟨(n, .o) :: ls, m, e⟩ => (Lft.take ⟨ls, m, e⟩).map (·.push n .t)

theorem add_tape (l : Lft) : l.add.tape = blk 1 l.tape := by
  obtain ⟨ls, m, e⟩ := l
  cases ls with
  | nil => rfl
  | cons a ls => rfl

theorem take_tape {l l' : Lft} (h : l.take = some l') : l.tape = blk 1 l'.tape := by
  obtain ⟨ls, m, e⟩ := l
  rcases ls with _ | ⟨⟨n, j⟩, ls⟩
  · cases m with
    | zero => cases h
    | succ m => cases h; rfl
  · cases n with
    | zero => cases h
    | succ n => cases h; rfl

theorem push_tape (l : Lft) (n : Nat) (j : J) : (l.push n j).tape = blk n (jn j l.tape) := rfl

/-- The trip over `n` blocks to an end that turns the head round. -/
theorem trip_blocks (n : Nat) {E E' : Tape} (h : ∀ Y, Rch (goL E Y) (atY E' (cons false Y))) (Y : Tape) :
    Rch (goL (blk n E) Y) (atY (blk n E') (cons false Y)) := by
  refine (left_blocks n E Y).trans ((h _).trans ?_)
  have e : cons false (rep n [true, true, false] Y) = rep n [false, true, true] (cons false Y) :=
    rep_rotate n [false] [true, true, false] [false, true, true] rfl Y
  rw [e]; exact right_blocks n E' (cons false Y)

theorem trip_ok {l l' : Lft} (h : l.trip = some l') (Y : Tape) :
    Rch (goL l.tape Y) (atY l'.tape (cons false Y)) := by
  obtain ⟨ls, m, e⟩ := l
  rcases ls with _ | ⟨⟨n, _ | _ | _⟩, ls⟩
  · cases h; exact sweep m e Y
  · cases h; exact trip_blocks n (fun Y => ⟨2, rfl⟩) Y
  · simp only [Lft.trip, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    have e1 : (Lft.mk ((n, .o) :: ls) m e).tape = blk n (jn .o (Lft.mk ls m e).tape) := rfl
    rw [e1, take_tape hp, push_tape]
    exact trip_blocks n (fun Y => ⟨4, rfl⟩) Y
  · cases h; exact trip_blocks n (fun Y => ⟨2, rfl⟩) Y

/-! ## The word right of the head -/

def w : List Nat → Tape
  | [] => blank
  | N :: L => cons true (cons false (ones N (w L)))

/-- `go l M L`: the head in D on the 0 of `0 1^M w(L)`.  `cv l q L`: the head in C on a 1 in front of the levels `l`, which it turns
into 1s, with `1^q w(L)` behind it. -/
inductive Sk where
  | go (l : Lft) (M : Nat) (L : List Nat)
  | cv (l : Lft) (q : Nat) (L : List Nat)
  deriving DecidableEq, Repr

def Sk.cfg : Sk → Config
  | .go l M L => atY l.tape (cons false (ones M (w L)))
  | .cv l q L => goL (cons true l.tape) (ones q (w L))

/-- **The rules.** -/
def rule : Sk → Option Sk
  | .go l 0 [] => some (.cv l 1 [])
  | .go l 1 [] => some (.cv l 0 [2])
  | .go l 2 [] => some (.go l.add 0 [])
  | .go l 0 [0] => some (.cv l 0 [2])
  | .go l 0 (N :: L) => some (.go (l.push 0 .z) N L)
  | .go l 1 (N :: L) => some (.go l.add N L)
  | .go l (M + 2) L => l.add.trip.map (.go · M L)
  | .cv ⟨[], m, false⟩ q L => some (.go ⟨[], 0, true⟩ (3 * m + 3 + q) L)
  | .cv ⟨[], m, true⟩ q L => if 3 ≤ m then some (.go ⟨[], 2, false⟩ (3 * m - 1 + q) L) else none
  | .cv ⟨(n, .z) :: ls, m, e⟩ q L => (Lft.trip ⟨ls, m, e⟩).map (.go · 0 ((3 * n + q + 1) :: L))
  | .cv ⟨(n, .t) :: ls, m, e⟩ q L => some (.cv ⟨ls, m, e⟩ 0 ((3 * n + q + 1) :: L))
  | .cv ⟨(n, .o) :: ls, m, e⟩ q L => (Lft.take ⟨ls, m, e⟩).map fun l => .go (l.push 0 .o) (3 * n + q + 3) L

/-- `c` runs to `c'` in at least one step. -/
def Adv (c c' : Config) : Prop := ∃ u, 0 < u ∧ steps u c = some c'

theorem Rch.adv {a b c : Config} (h : Rch a b) (h' : Adv b c) : Adv a c := by
  obtain ⟨t, h⟩ := h; obtain ⟨u, hu, h'⟩ := h'
  exact ⟨t + u, by omega, steps_seq H65944.trans h h'⟩

theorem Adv.rch {a b c : Config} (h : Adv a b) (h' : Rch b c) : Adv a c := by
  obtain ⟨t, ht, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨t + u, by omega, steps_seq H65944.trans h h'⟩

theorem ones_add (a b : Nat) (X : Tape) : ones (a + b) X = ones a (ones b X) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [show a + 1 + b = a + b + 1 by omega, ones_succ, ih]; rfl

/-- The blocks of a level become 1s. -/
theorem conv_run (n : Nat) (E : Tape) (q : Nat) (X : Tape) :
    Rch (goL (cons true (blk n E)) (ones q X)) (goL (cons true E) (ones (3 * n + q) X)) := by
  have e : cons true (blk n E) = rep n [true, false, false] (cons true E) :=
    rep_rotate n [true] [false, false, true] [true, false, false] rfl E
  rw [e, ones_add, ones_three]; exact conv_blocks n (cons true E) (ones q X)

theorem ones_w (M : Nat) (N : Nat) (L : List Nat) : ∃ Z, ones M (w (N :: L)) = cons true Z := by
  cases M with
  | zero => exact ⟨_, rfl⟩
  | succ M => exact ⟨_, rfl⟩

/-- Two 1s become a block, if there is a 1 behind them. -/
theorem eat_ok {l l' : Lft} (h : l.add.trip = some l') {Y : Tape} (hY : ∃ Z, Y = cons true Z) :
    Adv (atY l.tape (cons false (cons true (cons true Y)))) (atY l'.tape (cons false Y)) := by
  obtain ⟨Z, rfl⟩ := hY
  have h1 : Adv (atY l.tape (cons false (cons true (cons true (cons true Z))))) (goL (blk 1 l.tape) (cons true Z)) :=
    ⟨4, by omega, rfl⟩
  rw [← add_tape] at h1
  exact h1.rch (trip_ok h _)

/-- **Every rule holds**, for all lengths. -/
theorem rule_ok {s s' : Sk} (h : rule s = some s') : Adv s.cfg s'.cfg := by
  unfold rule at h
  split at h
  · cases h; exact ⟨2, by omega, rfl⟩
  · cases h; exact ⟨10, by omega, rfl⟩
  · cases h
    simp only [Sk.cfg, add_tape]
    have : cons false (ones 0 (w [])) = blank := cons_false_blank
    rw [this]; exact ⟨3, by omega, rfl⟩
  · cases h
    refine ⟨10, by omega, ?_⟩
    have : cons false (ones 0 (w [])) = blank := cons_false_blank
    simp only [Sk.cfg, w] at this ⊢
    simp only [ones, rep_zero] at this ⊢
    rw [this]; rfl
  · rename_i l N L h0
    cases h
    obtain ⟨Z, hZ⟩ : ∃ Z, ones N (w L) = cons true Z := by
      cases L with
      | cons N' L => exact ones_w N N' L
      | nil =>
        cases N with
        | zero => exact absurd rfl (h0 rfl)
        | succ N => exact ⟨_, rfl⟩
    refine ⟨8, by omega, ?_⟩
    simp only [Sk.cfg, w]
    rw [hZ]; rfl
  · cases h
    simp only [Sk.cfg, add_tape]
    exact ⟨3, by omega, rfl⟩
  · rename_i l M L h0
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l', hl, rfl⟩ := h
    refine eat_ok hl ?_
    cases L with
    | cons N L => exact ones_w M N L
    | nil =>
      cases M with
      | zero => exact absurd rfl (h0 rfl)
      | succ M => exact ⟨_, rfl⟩
  · rename_i m q L
    cases h
    refine (conv_run m _ q (w L)).adv ⟨9, by omega, ?_⟩
    rw [show 3 * m + 3 + q = 3 * m + q + 1 + 1 + 1 by omega]; rfl
  · rename_i m q L
    split at h
    · cases h
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
      refine (conv_run (p + 3) _ q (w L)).adv ⟨27, by omega, ?_⟩
      rw [show 3 * (p + 3) - 1 + q = 3 * p + q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show 3 * (p + 3) + q = 3 * p + q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; rfl
    · cases h
  · rename_i n ls m e q L
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l', hl, rfl⟩ := h
    refine (conv_run n _ q (w L)).adv ?_
    have h1 : Adv (goL (cons true (jn .z (Lft.mk ls m e).tape)) (ones (3 * n + q) (w L)))
        (goL (Lft.mk ls m e).tape (w ((3 * n + q + 1) :: L))) := ⟨3, by omega, rfl⟩
    exact h1.rch (trip_ok hl _)
  · rename_i n ls m e q L
    cases h
    exact (conv_run n _ q (w L)).adv ⟨3, by omega, rfl⟩
  · rename_i n ls m e q L
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    refine (conv_run n _ q (w L)).adv ?_
    show Adv (goL (cons true (jn .o (Lft.mk ls m e).tape)) _) _
    rw [take_tape hp]
    refine ⟨7, by omega, ?_⟩
    rw [show 3 * n + q + 3 = 3 * n + q + 1 + 1 + 1 by omega]; rfl

/-! ## Many rules -/

/-- `n` rules. -/
def rules : Nat → Sk → Option Sk
  | 0, s => some s
  | n + 1, s => (rule s).bind (rules n)

/-- `s` goes to `s'` by one or more rules. -/
def Run (s s' : Sk) : Prop := ∃ n, 0 < n ∧ rules n s = some s'

theorem rules_add {n k : Nat} {a b c : Sk} (h : rules n a = some b) (h' : rules k b = some c) :
    rules (n + k) a = some c := by
  induction n generalizing a with
  | zero => cases h; rwa [Nat.zero_add]
  | succ n ih =>
    rw [show n + 1 + k = n + k + 1 by omega]
    simp only [rules, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨d, hd, h⟩ := h
    exact ⟨d, hd, ih h⟩

theorem Run.trans {a b c : Sk} (h : Run a b) (h' : Run b c) : Run a c := by
  obtain ⟨n, hn, h⟩ := h; obtain ⟨k, _, h'⟩ := h'
  exact ⟨n + k, by omega, rules_add h h'⟩

theorem rules_ok {n : Nat} {s s' : Sk} (h : rules n s = some s') : ∃ u, n ≤ u ∧ steps u s.cfg = some s'.cfg := by
  induction n generalizing s with
  | zero => cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    simp only [rules, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨u, hu, h1⟩ := rule_ok hd
    obtain ⟨v, hv, h2⟩ := ih h
    exact ⟨u + v, by omega, steps_seq trans h1 h2⟩

theorem Run.adv {s s' : Sk} (h : Run s s') : Adv s.cfg s'.cfg := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨u, hu, h⟩ := rules_ok h
  exact ⟨u, by omega, h⟩

/-- **If the rules always have an answer, the machine never halts.** -/
theorem not_halts_of_rules (s : Sk) (h : ∀ n, rules n s ≠ none) : ¬ TM.Halts trans s.cfg := by
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun k => ∃ c', steps k s.cfg = some c') ?_ (fun _ h => h))
  intro n
  cases hs : rules n s with
  | none => exact absurd hs (h n)
  | some s' =>
    obtain ⟨u, hu, hr⟩ := rules_ok hs
    exact ⟨u, hu, _, hr⟩

end H65944
