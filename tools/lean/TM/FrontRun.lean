import TM.Front

/-!
# The two-word sweepers: rounds on whole digits and separators, as arithmetic

`TM.Front` shows that a round from a clean word always ends.  This file says what it leaves, by a small program on lists of
digits and separators (`step`), and proves the program right.  The state is a number `n` of visits still to be made to the
rest of the word, which is in one of four conditions (`Mode`): in step (`W`), or behind an extra `0` (`Z`), `1` (`O`) or
`10` (`F`).  Three patterns stop the program, because the round may then leave cells out of step:

* the front (`10`) reaches a digit 1 with no visits left;
* an extra `0` reaches a digit 0 or 1 with no visits left;
* an extra `1` reaches a digit 1 with no visits left.

A digit divides the number of visits by 3 and a separator doubles it.  So **the machine can only halt after the visits have
run out in front of a digit** (`not_halts_of_runs`).  Every visit takes at least one step, so the program also gives a
lower bound on the running time (`runs_steps`), which the kernel can compute. -/

namespace TM.Front

open TM.Push

/-! ## Several visits -/

/-- `n` visits lead from `y` to `y'`, in at least `c` steps. -/
inductive VS (V : Nat → Tape → Tape → Prop) : Nat → Nat → Tape → Tape → Prop
  | nil (y : Tape) : VS V 0 0 y y
  | cons {n j k c : Nat} {x y w : Tape} : V j x y → VS V n k y w → c ≤ j + k → VS V (n + 1) c x w

/-- The rules that all the tables share, with their steps. -/
structure CBase (V : Nat → Tape → Tape → Prop) : Prop where
  pos : ∀ {k u v}, V k u v → V (max k 1) u v
  t0 : ∀ u, V 1 (tk .d0 u) (tk .d1 u)
  t1 : ∀ u, V 1 (tk .d1 u) (tk .d2 u)
  t2 : ∀ {k u v}, V k u v → V k (tk .d2 u) (tk .d0 v)
  ts : ∀ {j k u v w}, V j u v → V k v w → V (j + k) (tk .sep u) (tk .sep w)
  z : ∀ u, V 1 (z u) (o u)
  o1 : ∀ u, V 1 (o (tk .d1 u)) (tk .sep u)

variable {V : Nat → Tape → Tape → Prop}

theorem VS.le {n c c' : Nat} {x y : Tape} (h : VS V n c x y) (e : c' ≤ c) : VS V n c' x y := by
  cases h with
  | nil => cases Nat.le_zero.1 e; exact .nil _
  | cons v h l => exact .cons v h (Nat.le_trans e l)

theorem VS.zero {c : Nat} {x y : Tape} (h : VS V 0 c x y) : x = y ∧ c = 0 := by cases h; exact ⟨rfl, rfl⟩

theorem VS.pop {n c : Nat} {x w : Tape} (h : VS V (n + 1) c x w) : ∃ j k y, V j x y ∧ VS V n k y w ∧ c ≤ j + k := by
  cases h with | cons v h l => exact ⟨_, _, _, v, h, l⟩

theorem VS.max (B : CBase V) {n c : Nat} {x y : Tape} (h : VS V n c x y) : VS V n (max c n) x y := by
  induction h with
  | nil => exact .nil _
  | cons v h l ih => exact .cons (B.pos v) ih (by omega)

theorem VS.sep (B : CBase V) {n c : Nat} {u v : Tape} (h : VS V (2 * n) c u v) : VS V n c (tk .sep u) (tk .sep v) := by
  induction n generalizing c u with
  | zero => obtain ⟨rfl, rfl⟩ := h.zero; exact .nil _
  | succ n ih =>
    obtain ⟨j, k, x, a, h, l⟩ := VS.pop (n := 2 * n + 1) h
    obtain ⟨j', k', x', a', h, l'⟩ := h.pop
    exact .cons (B.ts a a') (ih h) (by omega)

/-- `n` visits to a digit `r` (or to `r - 3`, one visit later). -/
theorem VS.digit (B : CBase V) {r c : Nat} (hr : r < 3) (n : Nat) {u v : Tape} (h : VS V ((n + r) / 3) c u v) :
    VS V n c (tk (digit r) u) (tk (digit ((n + r) % 3)) v) := by
  induction n generalizing r c u with
  | zero =>
    rw [show (0 + r) / 3 = 0 by omega] at h
    obtain ⟨rfl, rfl⟩ := h.zero
    rw [show (0 + r) % 3 = r by omega]
    exact .nil _
  | succ n ih =>
    match r, hr with
    | 0, _ =>
      have := ih (r := 1) (by omega) (by rwa [show n + 1 = n + 1 + 0 by omega])
      exact .cons (B.t0 u) this (by omega)
    | 1, _ =>
      have := ih (r := 2) (by omega) (by rwa [show n + 2 = n + 1 + 1 by omega])
      exact .cons (B.t1 u) this (by omega)
    | 2, _ =>
      rw [show (n + 1 + 2) / 3 = n / 3 + 1 by omega] at h
      obtain ⟨j, k, x, a, h, l⟩ := h.pop
      have := ih (r := 0) (by omega) h
      rw [show (n + 1 + 2) % 3 = (n + 0) % 3 by omega]
      exact .cons (B.t2 a) this l

/-! ## The program -/

inductive Mode | W | Z | O | F

/-- `n` visits still to be made to the rest `l` of the word, which is behind the cells of `m`. -/
structure St where
  m : Mode
  n : Nat
  l : List Tok

def Mode.tape : Mode → Tape → Tape
  | .W, u => u
  | .Z, u => z u
  | .O, u => o u
  | .F, u => a u

def St.tape (s : St) : Tape := s.m.tape (word s.l)

/-- `add`, by recursion on the word and with fuel for the number at its end. -/
def numF : Nat → Nat → List Tok
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => Front.digit ((n + 2) % 3) :: numF f ((n + 2) / 3)

def ad : List Tok → Nat → List Tok
  | l, 0 => l
  | [], n + 1 => numF (n + 1) (n + 1)
  | .d0 :: l, n + 1 => Front.digit ((n + 1) % 3) :: ad l ((n + 1) / 3)
  | .d1 :: l, n + 1 => Front.digit ((n + 2) % 3) :: ad l ((n + 2) / 3)
  | .d2 :: l, n + 1 => Front.digit ((n + 3) % 3) :: ad l ((n + 3) / 3)
  | .sep :: l, n + 1 => .sep :: ad l (2 * (n + 1))

theorem numF_eq (f n : Nat) (h : n ≤ f) : numF f n = num n := by
  induction f generalizing n with
  | zero => cases Nat.le_zero.1 h; exact num_zero.symm
  | succ f ih =>
    cases n with
    | zero => exact num_zero.symm
    | succ n => rw [numF, ih ((n + 2) / 3) (by omega), num_succ (n := n + 1) (by omega)]

theorem ad_eq (l : List Tok) (n : Nat) : ad l n = add n l := by
  induction l generalizing n with
  | nil => cases n with
    | zero => exact (add_zero _).symm
    | succ n => exact numF_eq _ _ (Nat.le_refl _)
  | cons t l ih => cases n with
    | zero => cases t <;> exact (add_zero _).symm
    | succ n => cases t <;> simp only [ad, add, ih]

/-- What the table does with `n + 1` visits when the front is at a digit 1: the cells it leaves, and what is still to do. -/
abbrev One := Nat → List Tok → List Tok × St

variable (V) in
def One.Ok (one : One) : Prop := ∀ n u c y, VS V (one n u).2.n c (one n u).2.tape (word y) →
  VS V (n + 1) c (a (tk .d1 (word u))) (word ((one n u).1 ++ y))

inductive Res
  | stop
  | done (l : List Tok)
  | go (p : List Tok) (s : St)

def step (one : One) : St → Res
  | ⟨.W, 0, l⟩ => .done l
  | ⟨.W, n + 1, []⟩ => .go [Front.digit ((n + 2) % 3)] ⟨.W, (n + 2) / 3, []⟩
  | ⟨.W, n + 1, .d0 :: l⟩ => .go [Front.digit ((n + 1) % 3)] ⟨.W, (n + 1) / 3, l⟩
  | ⟨.W, n + 1, .d1 :: l⟩ => .go [Front.digit ((n + 2) % 3)] ⟨.W, (n + 2) / 3, l⟩
  | ⟨.W, n + 1, .d2 :: l⟩ => .go [Front.digit ((n + 3) % 3)] ⟨.W, (n + 3) / 3, l⟩
  | ⟨.W, n + 1, .sep :: l⟩ => .go [.sep] ⟨.W, 2 * (n + 1), l⟩
  | ⟨.Z, 0, []⟩ => .done []
  | ⟨.Z, 0, .d0 :: _⟩ => .stop
  | ⟨.Z, 0, .d1 :: _⟩ => .stop
  | ⟨.Z, 0, .d2 :: l⟩ => .go [.d0] ⟨.Z, 0, l⟩
  | ⟨.Z, 0, .sep :: l⟩ => .go [.d0] ⟨.F, 0, l⟩
  | ⟨.Z, n + 1, l⟩ => .go [] ⟨.O, n, l⟩
  | ⟨.O, n, []⟩ => .go [] ⟨.W, n, [.d2]⟩
  | ⟨.O, n, .d0 :: l⟩ => .go [.sep] ⟨.W, 2 * n, l⟩
  | ⟨.O, 0, .d1 :: _⟩ => .stop
  | ⟨.O, n + 1, .d1 :: l⟩ => .go [.sep] ⟨.W, 2 * n, l⟩
  | ⟨.O, n, .d2 :: l⟩ => .go [Front.digit ((n + 1) % 3)] ⟨.Z, (n + 1) / 3, l⟩
  | ⟨.O, n, .sep :: l⟩ => .go [Front.digit ((n + 1) % 3)] ⟨.F, (n + 1) / 3, l⟩
  | ⟨.F, n, []⟩ => .go [] ⟨.W, n, [.d2]⟩
  | ⟨.F, n, .d0 :: l⟩ => .go [Front.digit ((n + 2) % 3)] ⟨.F, (n + 2) / 3, l⟩
  | ⟨.F, 0, .d1 :: _⟩ => .stop
  | ⟨.F, n + 1, .d1 :: l⟩ => .go (one n l).1 (one n l).2
  | ⟨.F, n, .d2 :: l⟩ => .go [.sep] ⟨.Z, 2 * n, l⟩
  | ⟨.F, n, .sep :: l⟩ => .go [.sep] ⟨.F, 2 * n, l⟩

theorem step_done {one : One} {s : St} {l : List Tok} (h : step one s = .done l) : VS V s.n 0 s.tape (word l) := by
  unfold step at h
  split at h <;> cases h
  · exact .nil _
  · show VS V 0 0 (cons false blank) blank
    rw [← blank_eq]; exact .nil _

theorem step_go (B : CBase V) {one : One} (H : one.Ok V) {s s' : St} {p y : List Tok} {c : Nat} (h : step one s = .go p s')
    (v : VS V s'.n c s'.tape (word y)) : VS V s.n c s.tape (word (p ++ y)) := by
  unfold step at h
  split at h <;> cases h
  · -- W, blank: a blank word takes a visit like `z blank`
    rename_i n
    have b : V 1 blank (tk .d2 blank) := by have := B.z blank; rwa [o_blank, z, ← blank_eq] at this
    have e : (n + 2) / 3 = n / 3 + (n % 3 + 2) / 3 := by omega
    exact .cons b (VS.digit B (r := 2) (by omega) n v) (by omega)
  · exact VS.digit B (r := 0) (by omega) _ v
  · exact VS.digit B (r := 1) (by omega) _ v
  · exact VS.digit B (r := 2) (by omega) _ v
  · exact v.sep B
  · obtain ⟨e, rfl⟩ := v.zero; show VS V 0 0 _ (tk .d0 (word y)); rw [← e]; exact .nil _
  · obtain ⟨e, rfl⟩ := v.zero; show VS V 0 0 _ (tk .d0 (word y)); rw [← e]; exact .nil _
  · exact .cons (B.z _) v (by omega)
  · show VS V _ c (o blank) _; rw [o_blank]; exact v
  · exact v.sep B
  · exact .cons (B.o1 _) (v.sep B) (by omega)
  · exact VS.digit B (r := 1) (by omega) _ v
  · exact VS.digit B (r := 1) (by omega) _ v
  · show VS V _ c (a blank) _; rw [a_blank]; exact v
  · exact VS.digit B (r := 2) (by omega) _ v
  · exact H _ _ _ _ v
  · exact v.sep B
  · exact v.sep B

/-! ### Running it

`eval` does the steps of `step`, one after another, in a form that the kernel computes quickly: `acc` is the word left behind
so far, backwards, and `c` the largest number of visits seen when the front was at a digit 1. -/

abbrev K := List Tok → Nat → Mode → Nat → List Tok → Option (List Tok × Nat)

/-- Leave the digit `n < 3` behind. -/
def goD (k : List Tok → Option (List Tok × Nat)) (acc : List Tok) : Nat → Option (List Tok × Nat)
  | 0 => k (.d0 :: acc) | 1 => k (.d1 :: acc) | _ => k (.d2 :: acc)
def evW (k : K) (acc : List Tok) (c n : Nat) (l : List Tok) : Option (List Tok × Nat) :=
  match n with
  | 0 => some (acc.reverseAux l, c)
  | n + 1 => match l with
    | [] => goD (fun a => k a c .W ((n + 2) / 3) []) acc ((n + 2) % 3)
    | t :: l => match t with
      | .d0 => goD (fun a => k a c .W ((n + 1) / 3) l) acc ((n + 1) % 3)
      | .d1 => goD (fun a => k a c .W ((n + 2) / 3) l) acc ((n + 2) % 3)
      | .d2 => goD (fun a => k a c .W ((n + 3) / 3) l) acc ((n + 3) % 3)
      | .sep => k (.sep :: acc) c .W (2 * (n + 1)) l
def evZ (k : K) (acc : List Tok) (c n : Nat) (l : List Tok) : Option (List Tok × Nat) :=
  match n with
  | 0 => match l with
    | [] => some (acc.reverseAux [], c)
    | t :: l => match t with
      | .d0 => none | .d1 => none
      | .d2 => k (.d0 :: acc) c .Z 0 l
      | .sep => k (.d0 :: acc) c .F 0 l
  | n + 1 => k acc c .O n l
def evO (k : K) (acc : List Tok) (c n : Nat) (l : List Tok) : Option (List Tok × Nat) :=
  match l with
  | [] => k acc c .W n [.d2]
  | t :: l => match t with
    | .d0 => k (.sep :: acc) c .W (2 * n) l
    | .d1 => match n with | 0 => none | n + 1 => k (.sep :: acc) c .W (2 * n) l
    | .d2 => goD (fun a => k a c .Z ((n + 1) / 3) l) acc ((n + 1) % 3)
    | .sep => goD (fun a => k a c .F ((n + 1) / 3) l) acc ((n + 1) % 3)
def evF (one : One) (k : K) (acc : List Tok) (c n : Nat) (l : List Tok) : Option (List Tok × Nat) :=
  match l with
  | [] => k acc c .W n [.d2]
  | t :: l => match t with
    | .d0 => goD (fun a => k a c .F ((n + 2) / 3) l) acc ((n + 2) % 3)
    | .d1 => match n with
      | 0 => none
      | n + 1 => match one n l with | (p, ⟨m, i, r⟩) => k (p.reverseAux acc) (max c n) m i r
    | .d2 => k (.sep :: acc) c .Z (2 * n) l
    | .sep => k (.sep :: acc) c .F (2 * n) l
/-- Run the program. -/
noncomputable def eval (one : One) (f : Nat) : K :=
  Nat.rec (fun _ _ _ _ _ => none) (fun _ k acc c m n l =>
    Mode.casesOn m (evW k acc c n l) (evZ k acc c n l) (evO k acc c n l) (evF one k acc c n l)) f

theorem goD_eq (k : List Tok → Option (List Tok × Nat)) (acc : List Tok) (n : Nat) :
    goD k acc n = k ([Front.digit n].reverseAux acc) := by
  match n with
  | 0 | 1 | _ + 2 => rfl

theorem eval_sound (B : CBase V) {one : One} (H : one.Ok V) (f : Nat) {acc l r : List Tok} {c c' n : Nat} {m : Mode}
    (h : eval one f acc c m n r = some (l, c')) :
    ∃ y k, l = acc.reverse ++ y ∧ VS V n k (m.tape (word r)) (word y) ∧ c' ≤ max c k := by
  induction f generalizing acc c m n r with
  | zero => cases h
  | succ f ih =>
    have fin {l' : List Tok} (e : step one ⟨m, n, r⟩ = .done l') (h : some (acc.reverseAux l', c) = some (l, c')) :
        ∃ y k, l = acc.reverse ++ y ∧ VS V n k (m.tape (word r)) (word y) ∧ c' ≤ max c k := by
      cases h
      exact ⟨l', _, List.reverseAux_eq, step_done e, by omega⟩
    have go {p : List Tok} {s : St} (d : Nat) (hd : d ≤ n) (e : step one ⟨m, n, r⟩ = .go p s)
        (h : eval one f (p.reverseAux acc) (max c d) s.m s.n s.l = some (l, c')) :
        ∃ y k, l = acc.reverse ++ y ∧ VS V n k (m.tape (word r)) (word y) ∧ c' ≤ max c k := by
      obtain ⟨y, k, rfl, v, l⟩ := ih h
      exact ⟨p ++ y, max k n, by simp [List.reverseAux_eq], (step_go B H e v).max B, by omega⟩
    have go' (p : List Tok) (m' : Mode) (i : Nat) (r' : List Tok) (e : step one ⟨m, n, r⟩ = .go p ⟨m', i, r'⟩)
        (h : eval one f (p.reverseAux acc) c m' i r' = some (l, c')) :=
      go 0 (Nat.zero_le _) e (by rwa [Nat.max_zero])
    have dig (x : Nat) (m' : Mode) (i : Nat) (r' : List Tok) (e : step one ⟨m, n, r⟩ = .go [Front.digit x] ⟨m', i, r'⟩)
        (h : goD (fun a => eval one f a c m' i r') acc x = some (l, c')) :=
      go' _ m' i r' e ((goD_eq _ _ _).symm.trans h)
    cases m
    · rcases n with _ | n
      · exact fin rfl h
      · rcases r with _ | ⟨_ | _ | _ | _, r⟩
        · exact dig ((n + 2) % 3) .W ((n + 2) / 3) [] rfl h
        · exact dig ((n + 1) % 3) .W ((n + 1) / 3) r rfl h
        · exact dig ((n + 2) % 3) .W ((n + 2) / 3) r rfl h
        · exact dig ((n + 3) % 3) .W ((n + 3) / 3) r rfl h
        · exact go' [.sep] .W (2 * (n + 1)) r rfl h
    · rcases n with _ | n
      · rcases r with _ | ⟨_ | _ | _ | _, r⟩
        · exact fin rfl h
        · cases h
        · cases h
        · exact go' [.d0] .Z 0 r rfl h
        · exact go' [.d0] .F 0 r rfl h
      · exact go' [] .O n r rfl h
    · rcases r with _ | ⟨_ | _ | _ | _, r⟩
      · exact go' [] .W n [.d2] (by cases n <;> rfl) h
      · exact go' [.sep] .W (2 * n) r (by cases n <;> rfl) h
      · rcases n with _ | n
        · cases h
        · exact go' [.sep] .W (2 * n) r rfl h
      · exact dig ((n + 1) % 3) .Z ((n + 1) / 3) r (by cases n <;> rfl) h
      · exact dig ((n + 1) % 3) .F ((n + 1) / 3) r (by cases n <;> rfl) h
    · rcases r with _ | ⟨_ | _ | _ | _, r⟩
      · exact go' [] .W n [.d2] (by cases n <;> rfl) h
      · exact dig ((n + 2) % 3) .F ((n + 2) / 3) r (by cases n <;> rfl) h
      · rcases n with _ | n
        · cases h
        · exact go (p := (one n r).1) (s := (one n r).2) n (by omega) rfl h
      · exact go' [.sep] .Z (2 * n) r (by cases n <;> rfl) h
      · exact go' [.sep] .F (2 * n) r (by cases n <;> rfl) h

/-- `k` rounds, each with at most `f` steps of the program; also the sum of the bounds. -/
noncomputable def runs (one : One) (f : Nat) : Nat → List Tok → Nat → Option (List Tok × Nat)
  | 0, l, t => some (l, t)
  | k + 1, l, t => match eval one f [] 0 .F 1 l with
    | none => none
    | some (l', c) => runs one f k l' (t + c)

/-! ## The tables: what the front does at a digit 1

The hypotheses are the first visit to `10 110 u`, one for each first token of `u` where that matters. -/

theorem after (B : CBase V) {n j k c : Nat} {x v y : Tape} (f : V j x (tk .sep v)) (h : VS V (2 * n) k v y)
    (l : c ≤ j + k) : VS V (n + 1) c x (tk .sep y) := .cons f (h.sep B) l

/-- The front leaves `0 10` and adds 1 behind it. -/
def oneA : One := fun n u => ([Front.digit (n % 3)], ⟨.F, 1 + n / 3, ad u 1⟩)

theorem oneA_ok (B : CBase V) (inc : ∀ l, V 0 (word l) (word (add 1 l)))
    (f : ∀ {j k u v w}, V j u v → V k (a v) w → V (j + k) (a (tk .d1 u)) (tk .d0 w)) : oneA.Ok V := by
  intro n u c y h
  have h : VS V (1 + n / 3) c (a (word (ad u 1))) (word y) := h
  rw [ad_eq, Nat.add_comm] at h
  obtain ⟨j, k, w, v, h, l⟩ := h.pop
  exact .cons (f (inc u) v) (VS.digit B (r := 0) (by omega) n h) (by omega)

/-- The front leaves a separator and an extra `1`. -/
def oneB : One := fun n u => ([.sep], ⟨.O, 2 * n + 1, u⟩)

theorem oneB_ok (B : CBase V) (f : ∀ {k u v}, V k (o u) v → V k (a (tk .d1 u)) (tk .sep v)) : oneB.Ok V := by
  intro n u c y h
  obtain ⟨j, k, w, v, h, l⟩ := VS.pop (n := 2 * n) h
  exact after B (f v) h l

/-- The front leaves a separator and an extra `10`, `s` more visits before a digit 0. -/
def oneC (s : Nat) (e : List Tok) : One := fun n u => match u with
  | [] => ([.sep], ⟨.W, 2 * n, e⟩)
  | .d0 :: u => ([.sep, .sep], ⟨.W, s + 4 * n, u⟩)
  | .d1 :: u => ([.sep, .sep], ⟨.W, 4 * n, u⟩)
  | .d2 :: u => ([.sep, Front.digit ((2 * n + 2) % 3)], ⟨.Z, (2 * n + 2) / 3, u⟩)
  | .sep :: u => ([.sep, Front.digit ((2 * n + 2) % 3)], ⟨.F, (2 * n + 2) / 3, u⟩)

theorem oneC_ok (B : CBase V) {s : Nat} {e : List Tok} (fb : V 1 (a (tk .d1 blank)) (tk .sep (word e)))
    (f0 : ∀ {n c u y}, VS V (s + n) c u y → ∃ j k v, V j (a (tk .d1 (tk .d0 u))) (tk .sep (tk .sep v)) ∧ VS V n k v y ∧ c ≤ j + k)
    (f1 : ∀ u, V 1 (a (tk .d1 (tk .d1 u))) (tk .sep (tk .sep u)))
    (f2 : ∀ u, V 1 (a (tk .d1 (tk .d2 u))) (tk .sep (tk .d2 (z u))))
    (fs : ∀ u, V 1 (a (tk .d1 (tk .sep u))) (tk .sep (tk .d2 (a u)))) : (oneC s e).Ok V := by
  intro n u c y h
  rcases u with _ | ⟨_ | _ | _ | _, u⟩
  · exact after B fb h (by omega)
  · obtain ⟨j, k, v, f, h, l⟩ := f0 h
    exact after B f (VS.sep B (n := 2 * n) (by rwa [show 2 * (2 * n) = 4 * n by omega])) l
  · exact after B (f1 _) (VS.sep B (n := 2 * n) (by rwa [show 2 * (2 * n) = 4 * n by omega])) (Nat.le_add_left _ _)
  · exact after B (f2 _) (VS.digit B (r := 2) (by omega) _ h) (by omega)
  · exact after B (fs _) (VS.digit B (r := 2) (by omega) _ h) (by omega)

/-- As `oneC`, but the visits before a digit 0 or 1 also go through a separator. -/
def oneD (s : Nat) (e : List Tok) : One := fun n u => match u with
  | [] => ([.sep], ⟨.W, 2 * n, e⟩)
  | .d0 :: u => ([.sep, .sep], ⟨.W, s + (2 + 4 * n), u⟩)
  | .d1 :: u => ([.sep, .sep], ⟨.W, 2 + 4 * n, u⟩)
  | .d2 :: u => ([.sep, Front.digit ((2 * n) % 3)], ⟨.O, 2 * n / 3, u⟩)
  | .sep :: u => ([.sep, Front.digit ((2 * n) % 3)], ⟨.F, 2 * n / 3 + 1, u⟩)

theorem oneD_ok (B : CBase V) {s : Nat} {e : List Tok} (fb : V 1 (a (tk .d1 blank)) (tk .sep (word e)))
    (f0 : ∀ {n c u y}, VS V (s + n) c u y → ∃ i m v, VS V n m v y ∧ c ≤ i + m ∧
      ∀ {j w}, V j (tk .sep v) w → V (i + j) (a (tk .d1 (tk .d0 u))) (tk .sep w))
    (f1 : ∀ {j u w}, V j (tk .sep u) w → V j (a (tk .d1 (tk .d1 u))) (tk .sep w))
    (f2 : ∀ u, V 1 (a (tk .d1 (tk .d2 u))) (tk .sep (tk .d0 (o u))))
    (fs : ∀ {j u w}, V j (tk .d2 (a u)) w → V j (a (tk .d1 (tk .sep u))) (tk .sep w)) : (oneD s e).Ok V := by
  have two : ∀ {n c u y}, VS V (2 + 4 * n) c u y → ∃ j k w, V j (tk .sep u) w ∧ VS V (2 * n) k w (tk .sep y) ∧ c ≤ j + k := by
    intro n c u y h
    exact (VS.sep B (n := 2 * n + 1) (by rwa [show 2 * (2 * n + 1) = 2 + 4 * n by omega])).pop
  intro n u c y h
  rcases u with _ | ⟨_ | _ | _ | _, u⟩
  · exact after B fb h (by omega)
  · obtain ⟨i, m, v, h, l, f⟩ := f0 h
    obtain ⟨j, k, w, g, h, l'⟩ := two h
    exact after B (f g) h (by omega)
  · obtain ⟨j, k, w, g, h, l⟩ := two h
    exact after B (f1 g) h l
  · exact after B (f2 _) (VS.digit B (r := 0) (by omega) _ h) (by omega)
  · have := VS.digit B (r := 2) (by omega) (2 * n + 1) (by rwa [show (2 * n + 1 + 2) / 3 = 2 * n / 3 + 1 by omega])
    obtain ⟨j, k, w, g, h, l⟩ := this.pop
    rw [show (2 * n + 1 + 2) % 3 = 2 * n % 3 by omega] at h
    exact after B (fs g) h l

/-- The front leaves a separator; before a digit 0 it also leaves an extra `1`. -/
def oneE : One := fun n u => match u with
  | [] => ([.sep], ⟨.W, 2 * n, [.d1]⟩)
  | .d0 :: u => ([.sep], ⟨.O, 2 * n, .d1 :: u⟩)
  | .d1 :: u => ([.sep, Front.digit ((2 * n + 1) % 3)], ⟨.Z, (2 * n + 1) / 3, u⟩)
  | .d2 :: u => ([.sep, .sep], ⟨.W, 1 + 4 * n, u⟩)
  | .sep :: u => ([.sep, Front.digit ((2 * n + 1) % 3)], ⟨.F, (2 * n + 1) / 3, ad u 2⟩)

theorem oneE_ok (B : CBase V) (inc : ∀ l n, V 0 (word (add n l)) (word (add (n + 1) l)))
    (fb : V 1 (a (tk .d1 blank)) (tk .sep (word [.d1])))
    (f0 : ∀ u, V 1 (a (tk .d1 (tk .d0 u))) (tk .sep (o (tk .d1 u))))
    (f1 : ∀ u, V 1 (a (tk .d1 (tk .d1 u))) (tk .sep (tk .d1 (z u))))
    (f2 : ∀ {j u v}, V j u v → V j (a (tk .d1 (tk .d2 u))) (tk .sep (tk .sep v)))
    (fs : ∀ {j k u v w}, V j u v → V k v w → V (j + k) (a (tk .d1 (tk .sep u))) (tk .sep (tk .d1 (a w)))) : oneE.Ok V := by
  intro n u c y h
  rcases u with _ | ⟨_ | _ | _ | _, u⟩
  · exact after B fb h (by omega)
  · exact after B (f0 _) h (by omega)
  · exact after B (f1 _) (VS.digit B (r := 1) (by omega) _ h) (by omega)
  · have h : VS V (1 + 4 * n) c (word u) (word y) := h
    rw [Nat.add_comm] at h
    obtain ⟨j, k, v, f, h, l⟩ := h.pop
    exact after B (f2 f) (VS.sep B (n := 2 * n) (by rwa [show 2 * (2 * n) = 4 * n by omega])) l
  · have h : VS V ((2 * n + 1) / 3) c (a (word (ad u 2))) (word y) := h
    rw [ad_eq] at h
    have i := inc u 0
    rw [add_zero] at i
    exact after B (fs i (inc u 1)) (VS.digit B (r := 1) (by omega) _ h) (by omega)

/-- A run through the word from state F that turns back at a digit 0 ... -/
def through : Nat → List Tok → List Tok × St
  | m, [] => ([], ⟨.W, m, [.d2]⟩)
  | m, .d0 :: u => ([.sep], ⟨.W, 2 * m, u⟩)
  | m, .d1 :: u => (Front.digit (m % 3) :: (through (m / 3 + 1) u).1, (through (m / 3 + 1) u).2)
  | m, .d2 :: u => ([Front.digit (m % 3)], ⟨.Z, m / 3 + 2, u⟩)
  | m, .sep :: u => ([Front.digit (m % 3)], ⟨.F, m / 3 + 2, u⟩)

/-- ... or at a digit 2. -/
def through' : Nat → List Tok → List Tok × St
  | m, [] => ([], ⟨.W, m, [.d0, .d2]⟩)
  | m, .d0 :: u => (Front.digit (m % 3) :: (through' (m / 3) u).1, (through' (m / 3) u).2)
  | m, .d1 :: u => ([Front.digit (m % 3)], ⟨.Z, m / 3 + 1, u⟩)
  | m, .d2 :: u => ([.sep], ⟨.W, 2 * m + 1, u⟩)
  | m, .sep :: u => ([Front.digit (m % 3)], ⟨.F, m / 3 + 1, ad u 2⟩)

def oneF : One := fun n u => (.sep :: (through (2 * n + 1) u).1, (through (2 * n + 1) u).2)
def oneG : One := fun n u => (.sep :: (through' (2 * n + 1) u).1, (through' (2 * n + 1) u).2)

/-- What a run through `u` leaves: it comes back over a `0` (`PE`) or a `1` (`PB`), and `m` visits follow. -/
def Turn (V PE PB : Nat → Tape → Tape → Prop) (m c : Nat) (u y : Tape) : Prop :=
  ∃ j k r, c ≤ j + k ∧ (PE j u r ∧ VS V m k (z r) y ∨ PB j u r ∧ VS V m k (o r) y)

theorem turn_ok (B : CBase V) {PE PB : Nat → Tape → Tape → Prop} {g : Nat → List Tok → List Tok × St}
    (fE : ∀ {j k u v w}, PE j u v → V k (z v) w → V (j + k) (a (tk .d1 u)) (tk .sep w))
    (fB : ∀ {j k u v w}, PB j u v → V k (o v) w → V (j + k) (a (tk .d1 u)) (tk .sep w))
    (h : ∀ u m c y, VS V (g m u).2.n c (g m u).2.tape (word y) → Turn V PE PB m c (word u) (word ((g m u).1 ++ y))) :
    One.Ok V fun n u => (.sep :: (g (2 * n + 1) u).1, (g (2 * n + 1) u).2) := by
  intro n u c y v
  obtain ⟨j, k, r, l, ⟨p, t⟩ | ⟨p, t⟩⟩ := h _ _ _ _ v
  · obtain ⟨j', k', w, f, t, l'⟩ := t.pop
    exact after B (fE p f) t (by omega)
  · obtain ⟨j', k', w, f, t, l'⟩ := t.pop
    exact after B (fB p f) t (by omega)

theorem oneF_ok (B : CBase V) {PE PB : Nat → Tape → Tape → Prop}
    (fE : ∀ {j k u v w}, PE j u v → V k (z v) w → V (j + k) (a (tk .d1 u)) (tk .sep w))
    (fB : ∀ {j k u v w}, PB j u v → V k (o v) w → V (j + k) (a (tk .d1 u)) (tk .sep w))
    (p0 : ∀ u, PB 1 (tk .d0 u) (tk .d0 u))
    (p1E : ∀ {j k u v w}, PE j u v → V k (z v) w → PE (j + k) (tk .d1 u) (a w))
    (p1B : ∀ {j k u v w}, PB j u v → V k (o v) w → PE (j + k) (tk .d1 u) (a w))
    (p2 : ∀ {j k u v w}, V j (z u) v → V k v w → PE (j + k) (tk .d2 u) (a w))
    (ps : ∀ {j k u v w}, V j (a u) v → V k v w → PE (j + k) (tk .sep u) (a w))
    (pn : PB 1 blank blank) : oneF.Ok V := by
  refine turn_ok B fE fB fun u => ?_
  induction u with
  | nil =>
    intro m c y h
    refine ⟨1, c, _, by omega, .inr ⟨pn, ?_⟩⟩
    rw [o_blank]; exact h
  | cons t u ih =>
    intro m c y h
    cases t with
    | d0 => exact ⟨1, c, _, by omega, .inr ⟨p0 _, VS.sep B (u := word u) h⟩⟩
    | d1 =>
      obtain ⟨j, k, r, l, ⟨p, t⟩ | ⟨p, t⟩⟩ := ih _ _ _ h
      · obtain ⟨j', k', w, f, t, l'⟩ := t.pop
        exact ⟨_, k', _, by omega, .inl ⟨p1E p f, VS.digit B (r := 0) (by omega) _ t⟩⟩
      · obtain ⟨j', k', w, f, t, l'⟩ := t.pop
        exact ⟨_, k', _, by omega, .inl ⟨p1B p f, VS.digit B (r := 0) (by omega) _ t⟩⟩
    | d2 =>
      obtain ⟨j, k, v, f, t, l⟩ := VS.pop (n := m / 3 + 1) h
      obtain ⟨j', k', w, f', t, l'⟩ := t.pop
      exact ⟨_, k', _, by omega, .inl ⟨p2 f f', VS.digit B (r := 0) (by omega) _ t⟩⟩
    | sep =>
      obtain ⟨j, k, v, f, t, l⟩ := VS.pop (n := m / 3 + 1) h
      obtain ⟨j', k', w, f', t, l'⟩ := t.pop
      exact ⟨_, k', _, by omega, .inl ⟨ps f f', VS.digit B (r := 0) (by omega) _ t⟩⟩

theorem oneG_ok (B : CBase V) (inc : ∀ l n, V 0 (word (add n l)) (word (add (n + 1) l)))
    {PE PB : Nat → Tape → Tape → Prop}
    (fE : ∀ {j k u v w}, PE j u v → V k (z v) w → V (j + k) (a (tk .d1 u)) (tk .sep w))
    (fB : ∀ {j k u v w}, PB j u v → V k (o v) w → V (j + k) (a (tk .d1 u)) (tk .sep w))
    (p0E : ∀ {j u v}, PE j u v → PE j (tk .d0 u) (a (z v)))
    (p0B : ∀ {j u v}, PB j u v → PE j (tk .d0 u) (a (o v)))
    (p1 : ∀ {j u v}, V j (z u) v → PE j (tk .d1 u) (a v))
    (p2 : ∀ {j u v}, V j u v → PB j (tk .d2 u) (tk .d0 v))
    (ps : ∀ {i j k u v w x}, V i u v → V j v w → V k (a w) x → PE (i + j + k) (tk .sep u) (a x))
    {rn : Tape} (pn : PE 1 blank rn) (en : z rn = word [.d0, .d2]) : oneG.Ok V := by
  refine turn_ok B fE fB fun u => ?_
  induction u with
  | nil =>
    intro m c y h
    refine ⟨1, c, _, by omega, .inl ⟨pn, ?_⟩⟩
    rw [en]; exact h
  | cons t u ih =>
    intro m c y h
    cases t with
    | d0 =>
      obtain ⟨j, k, r, l, ⟨p, t⟩ | ⟨p, t⟩⟩ := ih _ _ _ h
      · exact ⟨j, k, _, l, .inl ⟨p0E p, VS.digit B (r := 0) (by omega) _ t⟩⟩
      · exact ⟨j, k, _, l, .inl ⟨p0B p, VS.digit B (r := 0) (by omega) _ t⟩⟩
    | d1 =>
      obtain ⟨j, k, v, f, t, l⟩ := VS.pop (n := m / 3) h
      exact ⟨_, k, _, by omega, .inl ⟨p1 f, VS.digit B (r := 0) (by omega) _ t⟩⟩
    | d2 =>
      obtain ⟨j, k, v, f, t, l⟩ := VS.pop (n := 2 * m) h
      exact ⟨_, k, _, by omega, .inr ⟨p2 f, VS.sep B t⟩⟩
    | sep =>
      have h : VS V (m / 3 + 1) c (a (word (ad u 2))) (word y) := h
      rw [ad_eq] at h
      have i := inc u 0
      rw [add_zero] at i
      obtain ⟨j, k, v, f, t, l⟩ := h.pop
      exact ⟨_, k, _, by omega, .inl ⟨ps i (inc u 1) f, VS.digit B (r := 0) (by omega) _ t⟩⟩

section Machine

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {A B C D E X : Q}

theorem Visit.pos (hE : D ≠ E) (hX : D ≠ X) {k : Nat} {u v : Tape} (h : Visit δ D E X k u v) :
    Visit δ D E X (max k 1) u v := by
  obtain ⟨q, hq, r⟩ := h
  refine ⟨q, hq, fun R => ?_⟩
  obtain ⟨t, l, h⟩ := r R
  cases t with
  | zero =>
    have e : D = q := congrArg (fun c => c.map (·.st)) h |> Option.some.inj
    rcases hq with rfl | rfl
    · exact absurd e hE
    · exact absurd e hX
  | succ t => exact ⟨_, by omega, h⟩

/-- **`k` rounds of the program are `k` rounds of the machine, and take at least the steps it counts.** -/
theorem runs_steps (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C))
    (B' : CBase (Visit δ D E X)) {one : One} (H : one.Ok (Visit δ D E X)) {f k : Nat} {l l' : List Tok} {t t' : Nat}
    (e : runs one f k l t = some (l', t')) :
    ∃ s, k + t' ≤ t + s ∧ steps δ s (cfg A (word l)) = some (cfg A (word l')) := by
  induction k generalizing l t with
  | zero => cases e; exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    unfold runs at e
    split at e
    · cases e
    · rename_i y c e'
      obtain ⟨s, hs, r⟩ := ih e
      obtain ⟨_, j, rfl, v, l⟩ := eval_sound B' H f e'
      obtain ⟨i, j', x, v, w, l'⟩ := VS.pop (n := 0) v
      obtain ⟨rfl, rfl⟩ := w.zero
      obtain ⟨s', hs', r'⟩ := round δ h hX v
      exact ⟨s' + 1 + s, by omega, steps_seq δ r' r⟩

/-- **The machine never halts if the program never stops.** -/
theorem not_halts_of_runs (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C))
    (B' : CBase (Visit δ D E X)) {one : One} (H : one.Ok (Visit δ D E X)) {l : List Tok} {n : Nat} {c : Cfg Q}
    (hs : steps δ n c = some (cfg A (word l))) (hr : ∀ k, ∃ f, (runs one f k l 0).isSome) : ¬ Halts δ c := by
  refine not_halts_of_forall δ fun m => ?_
  obtain ⟨f, hf⟩ := hr m
  obtain ⟨⟨l', t⟩, e⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨s, l, r⟩ := runs_steps h hX B' H e
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m ≤ n + s by omega)
  exact steps_le δ (hd ▸ steps_seq δ hs r)

/-- **A lower bound on the running time**: after `T` steps the machine is still running. -/
theorem runs_bound (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C))
    (B' : CBase (Visit δ D E X)) {one : One} (H : one.Ok (Visit δ D E X)) {l : List Tok} {n f k T : Nat} {c : Cfg Q}
    (hs : steps δ n c = some (cfg A (word l)))
    (e : (match runs one f k l 0 with | none => false | some (_, t) => Nat.ble T t) = true) :
    ∃ c', steps δ T c = some c' := by
  split at e
  · cases e
  · rename_i l' t e'
    obtain ⟨s, l, r⟩ := runs_steps h hX B' H e'
    have := Nat.le_of_ble_eq_true e
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show T ≤ n + s by omega)
    exact steps_le δ (hd ▸ steps_seq δ hs r)

theorem steps_of_mir [DecidableEq Q] {q : Q} {n : Nat} (h : ∃ c, steps (mir δ) n (blankCfg q) = some c) :
    ∃ c, steps δ n (blankCfg q) = some c := by
  obtain ⟨c, h⟩ := h
  rw [← show mirrorCfg id (blankCfg q) = blankCfg q from mirrorCfg_blank id q, mir_steps] at h
  cases e : steps δ n (blankCfg q) with
  | none => rw [e] at h; cases h
  | some d => exact ⟨d, rfl⟩

end Machine

end TM.Front
