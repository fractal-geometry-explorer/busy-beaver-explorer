import Steady

/-!
# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA: a checked simulator with symbolic counts

A side of the tape is a list of items, nearest first: single cells, and blocks of `n` equal tokens `t_(3j+2)`, where `n`
is a linear form `a + b i + c x + d y`.  A block reads `tT`, `tW` (after a sweep to the left) or `tV` (left of the head).
`move` makes one ordinary step on the cells next to the head, crosses a whole block with `rsweep` or `lsweep`, re-brackets
`010 tW = tT 010`, or rewrites the side without changing the tape (takes one token out of a block, reads a spelled
token).  `move_sound`: a move is a run of the machine for every value of the variables.

`check` runs a list of commands: so many moves, or a loop.  A loop is a state `T` with counts in `x` and `y`; if a
number of moves takes `T` at `(x, y + 1)` to `T` at `(x + 1, y)`, then `T` at `(0, J)` reaches `T` at `(J, 0)`.
-/

namespace H124153

open TM

/-- `c'` is reached from `c`. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {a b c : Config} : Reach a b → Reach b c → Reach a c
  | ⟨m, hm⟩, ⟨n, hn⟩ => ⟨m + n, steps_seq _ hm hn⟩

theorem Reach.halts_iff {a b : Config} : Reach a b → (Halts H124153.trans a ↔ Halts H124153.trans b)
  | ⟨_, h⟩ => halts_iff_of_steps' H124153.trans h

/-! ## Linear counts -/

/-- `a + b i + c x + d y`. -/
structure Lin where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

/-- Values of `i`, `x`, `y`. -/
structure Env where
  i : Nat
  x : Nat
  y : Nat

namespace Lin

def ev (e : Env) (n : Lin) : Nat := n.a + n.b * e.i + n.c * e.x + n.d * e.y

def k (a : Nat) : Lin := ⟨a, 0, 0, 0⟩

def add (m n : Lin) : Lin := ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d⟩

def isZero (n : Lin) : Bool := n.a == 0 && n.b == 0 && n.c == 0 && n.d == 0

def smul (s : Nat) (n : Lin) : Lin := ⟨s * n.a, s * n.b, s * n.c, s * n.d⟩

/-- Put linear forms for `i`, `x` and `y`. -/
def sub (i x y n : Lin) : Lin := add (add (add (k n.a) (smul n.b i)) (smul n.c x)) (smul n.d y)

theorem ev_k (e : Env) (a : Nat) : (k a).ev e = a := by simp [ev, k]

theorem ev_add (e : Env) (m n : Lin) : (add m n).ev e = m.ev e + n.ev e := by
  simp only [ev, add, Nat.add_mul]; omega

theorem ev_smul (e : Env) (s : Nat) (n : Lin) : (smul s n).ev e = s * n.ev e := by
  simp only [ev, smul, Nat.mul_add, Nat.mul_assoc]

theorem ev_sub (e : Env) (i x y n : Lin) : (sub i x y n).ev e = n.ev ⟨i.ev e, x.ev e, y.ev e⟩ := by
  simp only [sub, ev_add, ev_smul, ev_k]; rfl

theorem ev_zero (e : Env) {n : Lin} (h : n.isZero = true) : n.ev e = 0 := by
  obtain ⟨a, b, c, d⟩ := n
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  simp [ev]

theorem ev_succ (e : Env) (a b c d : Nat) : (Lin.mk (a + 1) b c d).ev e = (Lin.mk a b c d).ev e + 1 := by
  simp only [ev]; omega

end Lin

/-! ## Sides -/

/-- How a block of tokens reads. -/
inductive Form where
  | T | W | V
  deriving DecidableEq

/-- `n` tokens `t_(3j+2)` as cells, nearest first. -/
def Form.word (j n : Nat) : Form → List Bool
  | .T => tT (List.replicate n j)
  | .W => tW (List.replicate n j)
  | .V => tV (List.replicate n j)

inductive Item where
  | c (a : Bool)
  | b (f : Form) (j : Nat) (n : Lin)
  deriving DecidableEq

abbrev Side := List Item

/-- The tape a side stands for, blank beyond. -/
def den (e : Env) : Side → Tape
  | [] => blank
  | .c a :: s => cons a (den e s)
  | .b f j n :: s => app (f.word j (n.ev e)) (den e s)

theorem tW_append (l₁ l₂ : List Nat) : tW (l₁ ++ l₂) = tW l₁ ++ tW l₂ := by
  induction l₁ with
  | nil => rfl
  | cons j l ih => simp [tW, ih]

theorem tV_append (l₁ l₂ : List Nat) : tV (l₁ ++ l₂) = tV l₂ ++ tV l₁ := by
  induction l₁ with
  | nil => simp [tV]
  | cons j l ih => simp [tV, ih]

theorem word_add (f : Form) (j m n : Nat) : f.word j (m + n) = f.word j m ++ f.word j n := by
  cases f
  · simp only [Form.word, ← List.replicate_append_replicate, tT_append]
  · simp only [Form.word, ← List.replicate_append_replicate, tW_append]
  · simp only [Form.word, Nat.add_comm m n, ← List.replicate_append_replicate, tV_append]

/-- The cells of one token. -/
def Form.one (j : Nat) : Form → List Bool
  | .T => tk j
  | .W => wk j
  | .V => vrev j

theorem word_one (f : Form) (j : Nat) : f.word j 1 = f.one j := by
  cases f <;> simp [Form.word, Form.one, tT, tW, tV]

theorem word_zero (f : Form) (j : Nat) : f.word j 0 = [] := by cases f <;> rfl

/-- Put a block in front of a side, joined with an equal block that is there. -/
def push (f : Form) (j : Nat) (n : Lin) (s : Side) : Side :=
  if n.isZero then s else
  match s with
  | .b f' j' m :: s' => if f' = f ∧ j' = j then .b f j (n.add m) :: s' else .b f j n :: s
  | s => .b f j n :: s

theorem den_push (e : Env) (f : Form) (j : Nat) (n : Lin) (s : Side) :
    den e (push f j n s) = app (f.word j (n.ev e)) (den e s) := by
  unfold push
  split
  · rename_i h; rw [Lin.ev_zero e h, word_zero]; rfl
  · split
    · split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h
        simp only [den, Lin.ev_add, word_add, app_app]
      · rfl
    · rfl

/-- Cells in front of a side. -/
def cells : List Bool → Side → Side
  | [], s => s
  | a :: w, s => .c a :: cells w s

theorem den_cells (e : Env) (w : List Bool) (s : Side) : den e (cells w s) = app w (den e s) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [cells, den, ih]; rfl

/-- One token of a block as cells; `none` if the constant part of the count is 0. -/
def unroll (f : Form) (j : Nat) (n : Lin) (s : Side) : Option Side :=
  match n with
  | ⟨a + 1, b, c, d⟩ => some (cells (f.one j) (push f j ⟨a, b, c, d⟩ s))
  | _ => none

theorem den_unroll (e : Env) {f : Form} {j : Nat} {n : Lin} {s s' : Side} (h : unroll f j n s = some s') :
    den e s' = app (f.word j (n.ev e)) (den e s) := by
  unfold unroll at h
  split at h
  · cases h
    rw [den_cells, den_push, Lin.ev_succ, Nat.add_comm, word_add, word_one, app_app]
  · cases h

/-- Read a spelled token `t_(3j+2)` off a side. -/
def parse : Nat → Side → Option (Nat × Side)
  | 0, _ => none
  | f + 1, s =>
    match s with
    | .c false :: .c true :: .c false :: .c true :: .c false :: .c true :: s =>
      match parse f s with
      | some (j, s') => some (j + 1, s')
      | none => none
    | .c false :: .c true :: .c false :: .c true :: .c false :: s => some (0, s)
    | _ => none

theorem den_parse (e : Env) : ∀ (f : Nat) (s : Side) (j : Nat) (s' : Side), parse f s = some (j, s') →
    den e s = app (tk j) (den e s') := by
  intro f
  induction f with
  | zero => intro s j s' h; simp [parse] at h
  | succ f ih =>
    intro s j s' h
    simp only [parse] at h
    split at h
    · split at h
      · rename_i j0 s0 h0
        cases h
        simp only [den, ih _ _ _ h0]
        rfl
      · cases h
    · cases h; rfl
    · cases h

/-! ## Moves -/

/-- A state: left side, right side, state of the head.  `lc = true`: the head is on the nearest cell of the left side
(it is moving left); otherwise on the nearest cell of the right side. -/
structure SCfg where
  lc : Bool
  l : Side
  r : Side
  q : St
  deriving DecidableEq

def SCfg.den (e : Env) (s : SCfg) : Config :=
  if s.lc then lcfg (H124153.den e s.l) (H124153.den e s.r) s.q
  else ⟨H124153.den e s.l, H124153.den e s.r, s.q⟩

/-- One step with the symbol `a` under the head, `r` the rest of the right side. -/
def cellStep (a : Bool) (l r : Side) (q : St) : Option SCfg :=
  match trans q a with
  | none => none
  | some (w, .R, s) => some ⟨false, .c w :: l, r, s⟩
  | some (w, .L, s) => some ⟨true, l, .c w :: r, s⟩

/-- A cell under the head: read a token if the head can cross it, else make a step. -/
def cellMove (a : Bool) (l r : Side) (q : St) : Option SCfg :=
  match q, l with
  | .A, .c true :: .c true :: .c false :: l' =>
    match parse 9 (.c a :: r) with
    | some (j, r') => some ⟨false, .c true :: .c true :: .c false :: push .V j (.k 1) l', r', .A⟩
    | none => cellStep a l r q
  | _, _ => cellStep a l r q

def move (s : SCfg) : Option SCfg :=
  match s with
  | ⟨true, [], r, q⟩ => some ⟨false, [], .c false :: r, q⟩
  | ⟨true, .c a :: l, r, q⟩ => some ⟨false, l, .c a :: r, q⟩
  | ⟨true, .b .V j n :: l, r, .A⟩ => some ⟨true, l, push .W j n r, .A⟩
  | ⟨true, .b f j n :: l, r, q⟩ => (unroll f j n l).map fun l' => ⟨true, l', r, q⟩
  | ⟨false, .c true :: .c true :: .c false :: l, .b .T j n :: r, .A⟩ =>
    some ⟨false, .c true :: .c true :: .c false :: push .V j n l, r, .A⟩
  | ⟨false, l, .b f j n :: r, q⟩ => (unroll f j n r).map fun r' => ⟨false, l, r', q⟩
  | ⟨false, l, .c false :: .c true :: .c false :: .b .W j n :: r, q⟩ =>
    some ⟨false, l, push .T j n (.c false :: .c true :: .c false :: r), q⟩
  | ⟨false, l, .c a :: r, q⟩ => cellMove a l r q
  | ⟨false, l, [], q⟩ => cellMove false l [] q

theorem reach_of_eq {c d : Config} (h : c = d) : Reach c d := h ▸ Reach.refl c

theorem cellStep_sound (e : Env) {a : Bool} {l r : Side} {q : St} {s : SCfg} (h : cellStep a l r q = some s) :
    Reach ⟨den e l, cons a (den e r), q⟩ (s.den e) := by
  unfold cellStep at h
  split at h
  · cases h
  · rename_i w s' ht
    cases h
    exact ⟨1, steps_succ_of_step trans 0 (by simp [TM.step, ht, SCfg.den, den])⟩
  · rename_i w s' ht
    cases h
    exact ⟨1, steps_succ_of_step trans 0 (by simp [TM.step, ht, SCfg.den, den, lcfg])⟩

theorem cross_T (e : Env) (j : Nat) (n : Lin) (l r : Side) :
    Reach ⟨den e (.c true :: .c true :: .c false :: l), app (Form.T.word j (n.ev e)) (den e r), .A⟩
      ((⟨false, .c true :: .c true :: .c false :: push .V j n l, r, .A⟩ : SCfg).den e) := by
  refine ⟨_, (rsweep (List.replicate (n.ev e) j) (den e l) (den e r)).trans ?_⟩
  simp only [SCfg.den, den, den_push]
  rfl

theorem cellMove_sound (e : Env) {a : Bool} {l r : Side} {q : St} {s : SCfg} (h : cellMove a l r q = some s) :
    Reach ⟨den e l, cons a (den e r), q⟩ (s.den e) := by
  unfold cellMove at h
  split at h
  · split at h
    · rename_i l' _ j r' hp
      cases h
      have h1 := den_parse e _ _ _ _ hp
      have h2 := cross_T e j (.k 1) l' r'
      rw [Lin.ev_k, word_one] at h2
      show Reach ⟨_, den e (.c a :: r), .A⟩ _
      rw [h1]
      exact h2
    · exact cellStep_sound e h
  · exact cellStep_sound e h

/-- A move is a run of the machine, for every value of the variables. -/
theorem move_sound (e : Env) {s s' : SCfg} (h : move s = some s') : Reach (s.den e) (s'.den e) := by
  unfold move at h
  split at h
  · cases h; exact reach_of_eq rfl
  · cases h; exact reach_of_eq rfl
  · cases h
    rename_i j n l r
    refine ⟨_, (lsweep (List.replicate (n.ev e) j) (den e l) (den e r)).trans ?_⟩
    simp only [SCfg.den, den_push]
    rfl
  · rename_i f j n l r q _
    cases hu : unroll f j n l with
    | none => rw [hu] at h; cases h
    | some l' =>
      rw [hu] at h; cases h
      exact reach_of_eq (by simp only [SCfg.den, den_unroll e hu]; rfl)
  · cases h; exact cross_T e _ _ _ _
  · rename_i l f j n r q _
    cases hu : unroll f j n r with
    | none => rw [hu] at h; cases h
    | some r' =>
      rw [hu] at h; cases h
      exact reach_of_eq (by simp only [SCfg.den, den_unroll e hu]; rfl)
  · cases h
    rename_i l j n r q
    refine reach_of_eq ?_
    have := wt (List.replicate (n.ev e) j) (den e r)
    simp only [SCfg.den, den_push]
    show (⟨den e l, app [false, true, false] (app (tW _) (den e r)), q⟩ : Config) = _
    rw [this]; rfl
  · exact cellMove_sound e h
  · have := cellMove_sound e h
    have hb : cons false (den e []) = den e [] := cons_false_blank
    rw [hb] at this
    exact this

/-- `n` moves. -/
def moves : Nat → SCfg → Option SCfg
  | 0, s => some s
  | n + 1, s =>
    match move s with
    | none => none
    | some s' => moves n s'

theorem moves_sound (e : Env) : ∀ (n : Nat) (s s' : SCfg), moves n s = some s' → Reach (s.den e) (s'.den e) := by
  intro n
  induction n with
  | zero => intro s s' h; cases h; exact Reach.refl _
  | succ n ih =>
    intro s s' h
    simp only [moves] at h
    split at h
    · cases h
    · rename_i s1 h1
      exact (move_sound e h1).trans (ih _ _ h)

/-! ## Loops -/

def Item.sub (i x y : Lin) : Item → Item
  | .c a => .c a
  | .b f j n => .b f j (Lin.sub i x y n)

/-- Linear forms put for the variables of a state. -/
def SCfg.sub (i x y : Lin) (s : SCfg) : SCfg := ⟨s.lc, s.l.map (Item.sub i x y), s.r.map (Item.sub i x y), s.q⟩

theorem den_sub (e : Env) (i x y : Lin) (s : Side) :
    den e (s.map (Item.sub i x y)) = den ⟨i.ev e, x.ev e, y.ev e⟩ s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | c a => simp only [List.map_cons, Item.sub, den, ih]
    | b f j n => simp only [List.map_cons, Item.sub, den, ih, Lin.sub, Lin.ev_add, Lin.ev_smul, Lin.ev_k]; rfl

theorem SCfg.den_sub (e : Env) (i x y : Lin) (s : SCfg) :
    (s.sub i x y).den e = s.den ⟨i.ev e, x.ev e, y.ev e⟩ := by
  simp only [SCfg.den, SCfg.sub, H124153.den_sub]

def vi : Lin := ⟨0, 1, 0, 0⟩
def vx : Lin := ⟨0, 0, 1, 0⟩
def vy : Lin := ⟨0, 0, 0, 1⟩

inductive Cmd where
  /-- so many moves -/
  | run (n : Nat)
  /-- a loop, `J` times, so many moves each time; its state `T` is the present state with other counts for the blocks
  named by their place on the left and on the right side -/
  | loop (l r : List (Nat × Lin)) (J : Lin) (n : Nat)

/-- Other counts for the blocks at the given places (in rising order; `k` is the place of the first item). -/
def put (k : Nat) : List (Nat × Lin) → Side → Side
  | (p, n) :: ps, a :: s =>
    if k = p then (match a with | .b f j _ => .b f j n | a => a) :: put (k + 1) ps s else a :: put (k + 1) ((p, n) :: ps) s
  | _, s => s

def exec (s : SCfg) : Cmd → Option SCfg
  | .run n => moves n s
  | .loop l r J n =>
    let T : SCfg := ⟨s.lc, put 0 l s.l, put 0 r s.r, s.q⟩
    if T.sub vi (.k 0) J = s ∧ J.c = 0 ∧ J.d = 0
        ∧ moves n (T.sub vi vx ⟨1, 0, 0, 1⟩) = some (T.sub vi ⟨1, 0, 1, 0⟩ vy)
    then some (T.sub vi J (.k 0)) else none

def check (s : SCfg) : List Cmd → Option SCfg
  | [] => some s
  | c :: cs =>
    match exec s c with
    | none => none
    | some s' => check s' cs

/-- The variables outside a loop: `i` alone. -/
def at_ (i : Nat) : Env := ⟨i, 0, 0⟩

theorem ev_i (i x y : Nat) : vi.ev ⟨i, x, y⟩ = i := by simp [Lin.ev, vi]

theorem loop_sound {T : SCfg} {n : Nat}
    (h : moves n (T.sub vi vx ⟨1, 0, 0, 1⟩) = some (T.sub vi ⟨1, 0, 1, 0⟩ vy)) (i : Nat) :
    ∀ y x, Reach (T.den ⟨i, x, y⟩) (T.den ⟨i, x + y, 0⟩) := by
  intro y
  induction y with
  | zero => intro x; exact Reach.refl _
  | succ y ih =>
    intro x
    have h1 := moves_sound ⟨i, x, y⟩ _ _ _ h
    rw [SCfg.den_sub, SCfg.den_sub] at h1
    have e1 : (Lin.mk 1 0 0 1).ev ⟨i, x, y⟩ = y + 1 := by simp [Lin.ev]; omega
    have e2 : (Lin.mk 1 0 1 0).ev ⟨i, x, y⟩ = x + 1 := by simp [Lin.ev]; omega
    have e3 : vx.ev ⟨i, x, y⟩ = x := by simp [Lin.ev, vx]
    have e4 : vy.ev ⟨i, x, y⟩ = y := by simp [Lin.ev, vy]
    rw [e1, e2, e3, e4, ev_i] at h1
    have h2 := ih (x + 1)
    rw [show x + 1 + y = x + (y + 1) by omega] at h2
    exact h1.trans h2

theorem exec_sound (i : Nat) {s s' : SCfg} {c : Cmd} (h : exec s c = some s') :
    Reach (s.den (at_ i)) (s'.den (at_ i)) := by
  cases c with
  | run n => exact moves_sound _ _ _ _ h
  | loop l r J n =>
    simp only [exec] at h
    generalize SCfg.mk s.lc (put 0 l s.l) (put 0 r s.r) s.q = T at h
    split at h
    · rename_i hc
      obtain ⟨h1, _, _, h2⟩ := hc
      cases h
      rw [← h1, SCfg.den_sub, SCfg.den_sub]
      have := loop_sound h2 i (J.ev (at_ i)) 0
      rw [Nat.zero_add] at this
      simpa only [at_, ev_i, Lin.ev_k] using this
    · cases h

theorem check_sound (i : Nat) : ∀ (cs : List Cmd) (s s' : SCfg), check s cs = some s' →
    Reach (s.den (at_ i)) (s'.den (at_ i)) := by
  intro cs
  induction cs with
  | nil => intro s s' h; cases h; exact Reach.refl _
  | cons c cs ih =>
    intro s s' h
    simp only [check] at h
    split at h
    · cases h
    · rename_i s1 h1
      exact (exec_sound i h1).trans (ih _ _ h)

/-! ## The family `X 0 mid b` as a state -/

/-- `X 0 mid n` with a linear form for the number of tokens `t_5`. -/
def start (n : Lin) : SCfg :=
  ⟨false, cells gl [], [.b .T 0 (.k 6), .b .T 2 (.k 1), .b .T 0 (.k 3), .b .T 1 n, .b .T 0 (.k 1)], .A⟩

theorem start_den (e : Env) (n : Lin) : (start n).den e = X 0 [0, 0, 0, 2, 0, 0, 0] (n.ev e) := by
  have hz : [0, 0, 0] ++ List.replicate 0 1 ++ [0, 0, 0, 2, 0, 0, 0] ++ List.replicate (n.ev e) 1 ++ [0]
      = List.replicate 6 0 ++ (List.replicate 1 2 ++ (List.replicate 3 0 ++ (List.replicate (n.ev e) 1
        ++ List.replicate 1 0))) := by
    simp [List.replicate_succ]
  simp only [SCfg.den, start, X, hz, tT_append, ← app_app, den_cells, den, Lin.ev_k, Form.word]
  rfl

end H124153
