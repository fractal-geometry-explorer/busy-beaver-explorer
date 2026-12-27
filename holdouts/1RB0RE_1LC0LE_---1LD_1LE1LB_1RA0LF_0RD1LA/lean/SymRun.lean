import TM

/-!
# A small checked runner for rules with counts

A side of the tape is a list of single cells and of runs `w^(v+a)`, where `v` is 0 or one of the variables `x`, `y`, `p` and
`a` is a number, in front of a tape that is not known.  `go` makes ordinary steps, takes copies off a run while `a ≥ 1`,
and crosses a run `w^v` near the head at once when one copy is crossed in the same way each time.  Every move is proved for
all values of the variables, so one evaluation (`check`) proves a rule for every size (`check_sound`).  A wrong guess can
only make the run stand still.
-/

set_option linter.unusedSectionVars false

namespace SymRun

open TM

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `c'` is reached from `c`. -/
def Reach (c c' : Cfg Q) : Prop := ∃ n, steps δ n c = some c'

variable {δ}

theorem Reach.refl (c : Cfg Q) : Reach δ c c := ⟨0, rfl⟩

theorem Reach.trans {a b c : Cfg Q} (h : Reach δ a b) (k : Reach δ b c) : Reach δ a c :=
  let ⟨m, h⟩ := h; let ⟨n, k⟩ := k; ⟨m + n, steps_seq δ h k⟩

theorem Reach.of_eq {a b : Cfg Q} (h : a = b) : Reach δ a b := h ▸ Reach.refl a

/-- A cell, or the word `w` repeated `v + a` times (`v`: 0 for no variable, 1 for x, 2 for y, 3 for p). -/
inductive Item where
  | c (a : Bool)
  | r (w : List Bool) (v a : Nat)
  deriving DecidableEq

/-- The value of a variable. -/
def var (x y p : Nat) : Nat → Nat
  | 0 => 0
  | 1 => x
  | 2 => y
  | _ => p

/-- The tape a side stands for, in front of `T`. -/
def den (x y p : Nat) (T : Tape) : List Item → Tape
  | [] => T
  | .c a :: s => cons a (den x y p T s)
  | .r w v a :: s => rep (var x y p v + a) w (den x y p T s)

/-- Single cells. -/
def cs (w : List Bool) : List Item := w.map .c

theorem den_cs (x y p : Nat) (T : Tape) (w : List Bool) (s : List Item) :
    den x y p T (cs w ++ s) = app w (den x y p T s) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (cons a) ih

/-! ## Moves -/

/-- `k s`, with the list `s` written out first: this keeps the kernel from evaluating the same list many times. -/
def strict {α β : Type} : List β → (List β → α) → α
  | [], k => k []
  | a :: s, k => strict s fun s => k (a :: s)

theorem strict_eq {α β : Type} : ∀ (s : List β) (k : List β → α), strict s k = k s
  | [], _ => rfl
  | a :: s, k => strict_eq s fun s => k (a :: s)

/-- Steps on known cells until the head leaves them. -/
def cells : Nat → List Bool × List Bool × Q → List Bool × List Bool × Q
  | 0, c => c
  | n + 1, (l, b :: r, q) =>
    match δ q b, l with
    | some (a, .R, q'), l => cells n (a :: l, r, q')
    | some (a, .L, q'), x :: l => cells n (l, x :: a :: r, q')
    | _, l => (l, b :: r, q)
  | _ + 1, c => c

theorem step_reach {c c' : Cfg Q} (h : step δ c = some c') : Reach δ c c' :=
  ⟨1, by simp [steps, h]⟩

theorem cells_reach : ∀ (n : Nat) (c : List Bool × List Bool × Q) (L R : Tape),
    Reach δ ⟨app c.1 L, app c.2.1 R, c.2.2⟩
      ⟨app (cells (δ := δ) n c).1 L, app (cells (δ := δ) n c).2.1 R, (cells (δ := δ) n c).2.2⟩
  | 0, _, _, _ => .refl _
  | _ + 1, (_, [], _), _, _ => .refl _
  | n + 1, (l, b :: r, q), L, R => by
    unfold cells
    split
    · rename_i a q' h
      exact .trans (step_reach (by simp [step, h])) (cells_reach n _ L R)
    · rename_i a q' x l h
      exact .trans (step_reach (by simp [step, h])) (cells_reach n _ L R)
    · exact .refl _

theorem cross_r {q : Q} {u w v : List Bool}
    (h : ∀ L R, Reach δ ⟨app u L, app w R, q⟩ ⟨app (u ++ v) L, R, q⟩) (n : Nat) :
    ∀ L R, Reach δ ⟨app u L, rep n w R, q⟩ ⟨app u (rep n v L), R, q⟩ := by
  induction n with
  | zero => exact fun _ _ => .refl _
  | succ n ih =>
    intro L R
    have h2 := ih (app v L) R
    rw [rep_app_comm] at h2
    refine .trans (h L (rep n w R)) ?_
    rw [← app_app]; exact h2

theorem cross_l {q : Q} {u w v : List Bool}
    (h : ∀ L R, Reach δ ⟨app w L, app u R, q⟩ ⟨L, app (u ++ v) R, q⟩) (n : Nat) :
    ∀ L R, Reach δ ⟨rep n w L, app u R, q⟩ ⟨L, app u (rep n v R), q⟩ := by
  induction n with
  | zero => exact fun _ _ => .refl _
  | succ n ih =>
    intro L R
    have h2 := ih L (app v R)
    rw [rep_app_comm] at h2
    refine .trans (h (rep n w L) R) ?_
    rw [← app_app]; exact h2

/-- The first `n` single cells of a side, and the rest. -/
def lead : Nat → List Item → List Bool × List Item
  | n + 1, .c a :: s => match lead n s with
    | (u, t) => (a :: u, t)
  | _, s => ([], s)

theorem lead_den (x y p : Nat) (T : Tape) : ∀ (n : Nat) (s : List Item),
    den x y p T s = app (lead n s).1 (den x y p T (lead n s).2)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, .r .. :: _ => rfl
  | n + 1, .c a :: s => congrArg (cons a) (lead_den x y p T n s)

/-- What crosses one copy of `w` to the right with `u` behind the head: the word left behind. -/
def oneR (q : Q) (u w : List Bool) : Option (List Bool) :=
  let c := cells (δ := δ) 40 (u, w, q)
  if c.2.1 = [] ∧ c.2.2 = q ∧ c.1 = u ++ c.1.drop u.length then strict (c.1.drop u.length) some else none

def oneL (q : Q) (u w : List Bool) : Option (List Bool) :=
  let c := cells (δ := δ) 40 (w, u, q)
  if c.1 = [] ∧ c.2.2 = q ∧ c.2.1 = u ++ c.2.1.drop u.length then strict (c.2.1.drop u.length) some else none

theorem oneR_spec {q : Q} {u w v : List Bool} (h : oneR (δ := δ) q u w = some v) (L R : Tape) :
    Reach δ ⟨app u L, app w R, q⟩ ⟨app (u ++ v) L, R, q⟩ := by
  have k := cells_reach (δ := δ) 40 (u, w, q) L R
  unfold oneR at h
  dsimp only at h
  split at h
  · rename_i e
    rw [strict_eq] at h; cases h
    rw [e.1, e.2.1, e.2.2] at k
    exact k
  · cases h

theorem oneL_spec {q : Q} {u w v : List Bool} (h : oneL (δ := δ) q u w = some v) (L R : Tape) :
    Reach δ ⟨app w L, app u R, q⟩ ⟨L, app (u ++ v) R, q⟩ := by
  have k := cells_reach (δ := δ) 40 (w, u, q) L R
  unfold oneL at h
  dsimp only at h
  split at h
  · rename_i e
    rw [strict_eq] at h; cases h
    rw [e.1, e.2.1, e.2.2] at k
    exact k
  · cases h

/-- A configuration with known sides. -/
structure Sym (Q : Type) where
  l : List Item
  r : List Item
  q : Q

def Sym.cfg (c : Sym Q) (x y p : Nat) (L R : Tape) : Cfg Q := ⟨den x y p L c.l, den x y p R c.r, c.q⟩

/-- Cross the run `w^(v+a)` on the right with at most `n` cells behind the head. -/
def crossR (l : List Item) (w : List Bool) (v a : Nat) (r : List Item) (q : Q) : Nat → Option (Sym Q)
  | 0 => (oneR (δ := δ) q [] w).map fun z => ⟨.r z v a :: l, r, q⟩
  | n + 1 =>
    match oneR (δ := δ) q (lead (n + 1) l).1 w with
    | some z => some ⟨cs (lead (n + 1) l).1 ++ .r z v a :: (lead (n + 1) l).2, r, q⟩
    | none => crossR l w v a r q n

def crossL (w : List Bool) (v a : Nat) (l r : List Item) (q : Q) : Nat → Option (Sym Q)
  | 0 => none
  | n + 1 =>
    match oneL (δ := δ) q (lead (n + 1) r).1 w with
    | some z => some ⟨l, cs (lead (n + 1) r).1 ++ .r z v a :: (lead (n + 1) r).2, q⟩
    | none => crossL w v a l r q n

theorem crossR_reach (x y p : Nat) (L R : Tape) (l : List Item) (w : List Bool) (v a : Nat) (r : List Item) (q : Q)
    (d : Sym Q) : ∀ n, crossR (δ := δ) l w v a r q n = some d →
      Reach δ (Sym.cfg ⟨l, .r w v a :: r, q⟩ x y p L R) (d.cfg x y p L R)
  | 0, h => by
    unfold crossR at h
    cases e : oneR (δ := δ) q [] w with
    | none => rw [e] at h; cases h
    | some z =>
      rw [e] at h; cases h
      exact cross_r (u := []) (oneR_spec e) (var x y p v + a) _ _
  | n + 1, h => by
    unfold crossR at h
    split at h
    · rename_i z e
      cases h
      have k := cross_r (oneR_spec e) (var x y p v + a) (den x y p L (lead (n + 1) l).2) (den x y p R r)
      simp only [Sym.cfg, den_cs]
      rw [lead_den x y p L (n + 1) l]
      exact k
    · exact crossR_reach x y p L R l w v a r q d n h

theorem crossL_reach (x y p : Nat) (L R : Tape) (w : List Bool) (v a : Nat) (l r : List Item) (q : Q)
    (d : Sym Q) : ∀ n, crossL (δ := δ) w v a l r q n = some d →
      Reach δ (Sym.cfg ⟨.r w v a :: l, r, q⟩ x y p L R) (d.cfg x y p L R)
  | 0, h => by cases h
  | n + 1, h => by
    unfold crossL at h
    split at h
    · rename_i z e
      cases h
      have k := cross_l (oneL_spec e) (var x y p v + a) (den x y p L l) (den x y p R (lead (n + 1) r).2)
      simp only [Sym.cfg, den_cs]
      rw [lead_den x y p R (n + 1) r]
      exact k
    · exact crossL_reach x y p L R w v a l r q d n h

/-- Bring the first run of a side to the front: `x w^n = w'^n x`. -/
def front (s : List Item) : Option (List Bool × Nat × List Item) :=
  match lead 8 s with
  | (x, .r w (v + 1) 0 :: t) =>
    if x ++ w = (x ++ w).take w.length ++ x then
      strict ((x ++ w).take w.length) fun w => some (w, v + 1, cs x ++ t)
    else none
  | _ => none

theorem front_den (x y p : Nat) (T : Tape) {s t : List Item} {w : List Bool} {v : Nat} (h : front s = some (w, v, t)) :
    den x y p T s = den x y p T (.r w v 0 :: t) := by
  unfold front at h
  split at h
  · rename_i u w0 v0 t0 e
    split at h
    · rename_i g
      rw [strict_eq] at h; cases h
      rw [lead_den x y p T 8 s, e]
      show app u (rep _ w0 _) = rep _ _ (den x y p T (cs u ++ t0))
      rw [den_cs]
      exact rep_rotate _ u w0 _ g _
    · cases h
  · cases h

/-- Take one copy off the run at the front (or do nothing). -/
def unroll : List Item → List Item
  | .r w v (a + 1) :: s => cs w ++ .r w v a :: s
  | .r w 0 0 :: s => s
  | s => s

theorem unroll_den (x y p : Nat) (T : Tape) (s : List Item) : den x y p T (unroll s) = den x y p T s := by
  unfold unroll
  split
  · exact den_cs ..
  · exact (rep_zero ..).symm
  · rfl

/-- An ordinary step, or a copy taken off the run in the way. -/
def plain (c : Sym Q) : Sym Q :=
  match c with
  | ⟨l, .c b :: r, q⟩ =>
    match δ q b, l with
    | some (a, .R, q'), l => ⟨.c a :: l, r, q'⟩
    | some (a, .L, q'), .c x :: l => ⟨l, .c x :: .c a :: r, q'⟩
    | _, l => ⟨unroll l, .c b :: r, q⟩
  | ⟨l, r, q⟩ => ⟨l, unroll r, q⟩

theorem plain_reach (x y p : Nat) (L R : Tape) (c : Sym Q) :
    Reach δ (c.cfg x y p L R) ((plain (δ := δ) c).cfg x y p L R) := by
  unfold plain
  split
  · split
    · rename_i h; exact step_reach (by simp [Sym.cfg, den, step, h])
    · rename_i h; exact step_reach (by simp [Sym.cfg, den, step, h])
    · exact .of_eq (by simp only [Sym.cfg, unroll_den])
  · exact .of_eq (by simp only [Sym.cfg, unroll_den])

/-- Whether one copy of `w` can be crossed at all (a quick test that saves most failing attempts). -/
def fitsR (l : List Item) (w : List Bool) (q : Q) : Bool :=
  match cells (δ := δ) 40 ((lead 9 l).1, w, q) with
  | (_, [], q') => decide (q' = q)
  | _ => false

def fitsL (w : List Bool) (r : List Item) (q : Q) : Bool :=
  match cells (δ := δ) 40 (w, (lead 9 r).1, q) with
  | ([], _, q') => decide (q' = q)
  | _ => false

def jumpR (c : Sym Q) : Option (Sym Q) :=
  match front c.r with
  | some (w, v, r) => if fitsR (δ := δ) c.l w c.q then crossR (δ := δ) c.l w v 0 r c.q 9 else none
  | none => none

def jumpL (c : Sym Q) : Option (Sym Q) :=
  match front c.l with
  | some (w, v, l) => if fitsL (δ := δ) w c.r c.q then crossL (δ := δ) w v 0 l c.r c.q 9 else none
  | none => none

/-- Cross the first run on the right, or the first run on the left, if one of them is near and has only a variable. -/
def jump (c : Sym Q) : Option (Sym Q) :=
  match jumpR (δ := δ) c with
  | some d => some d
  | none => jumpL (δ := δ) c

theorem jumpR_reach (x y p : Nat) (L R : Tape) {c d : Sym Q} (h : jumpR (δ := δ) c = some d) :
    Reach δ (c.cfg x y p L R) (d.cfg x y p L R) := by
  unfold jumpR at h
  split at h
  · rename_i w v r hf
    split at h
    · have k := crossR_reach x y p L R c.l w v 0 r c.q d 9 h
      unfold Sym.cfg at k ⊢
      rw [front_den x y p R hf]; exact k
    · cases h
  · cases h

theorem jumpL_reach (x y p : Nat) (L R : Tape) {c d : Sym Q} (h : jumpL (δ := δ) c = some d) :
    Reach δ (c.cfg x y p L R) (d.cfg x y p L R) := by
  unfold jumpL at h
  split at h
  · rename_i w v l hf
    split at h
    · have k := crossL_reach x y p L R w v 0 l c.r c.q d 9 h
      unfold Sym.cfg at k ⊢
      rw [front_den x y p L hf]; exact k
    · cases h
  · cases h

theorem jump_reach (x y p : Nat) (L R : Tape) {c d : Sym Q} (h : jump (δ := δ) c = some d) :
    Reach δ (c.cfg x y p L R) (d.cfg x y p L R) := by
  unfold jump at h
  split at h
  · rename_i e; cases h; exact jumpR_reach x y p L R e
  · exact jumpL_reach x y p L R h

/-- How many cells there are before the first run with only a variable (at most `n`); a run that can still
give up a copy counts as 9 cells further away. -/
def room : Nat → List Item → Nat
  | 0, _ => 0
  | n + 1, .c _ :: s => room n s + 1
  | _ + 1, .r _ (_ + 1) a :: _ => if a = 0 then 0 else 9
  | n + 1, _ => n + 1

def plains : Nat → Sym Q → Sym Q
  | 0, c => c
  | n + 1, c => plains n (plain (δ := δ) c)

theorem plains_reach (x y p : Nat) (L R : Tape) : ∀ (n : Nat) (c : Sym Q),
    Reach δ (c.cfg x y p L R) ((plains (δ := δ) n c).cfg x y p L R)
  | 0, _ => .refl _
  | n + 1, c => .trans (plain_reach x y p L R c) (plains_reach x y p L R n _)

/-- One move: many ordinary steps while no such run is within 8 cells, else a crossing or one ordinary step. -/
def move (c : Sym Q) : Sym Q :=
  match min (room 40 c.l) (room 40 c.r) - 8 with
  | 0 => (jump (δ := δ) c).getD (plain (δ := δ) c)
  | n + 1 => plains (δ := δ) (n + 1) c

theorem move_reach (x y p : Nat) (L R : Tape) (c : Sym Q) :
    Reach δ (c.cfg x y p L R) ((move (δ := δ) c).cfg x y p L R) := by
  unfold move
  split
  · cases h : jump (δ := δ) c with
    | none => exact plain_reach x y p L R c
    | some d => exact jump_reach x y p L R h
  · exact plains_reach x y p L R _ c

def go : Nat → Sym Q → Sym Q
  | 0, c => c
  | n + 1, c => match move (δ := δ) c with
    | ⟨l, r, q⟩ => go n ⟨l, r, q⟩

theorem go_reach (x y p : Nat) (L R : Tape) : ∀ (n : Nat) (c : Sym Q),
    Reach δ (c.cfg x y p L R) ((go (δ := δ) n c).cfg x y p L R)
  | 0, _ => .refl _
  | n + 1, c => by
    have h := move_reach (δ := δ) x y p L R c
    unfold go
    split
    rename_i l r q e
    rw [e] at h
    exact .trans h (go_reach x y p L R n _)

/-! ## One form for each side: cells are pushed away from the head through the runs -/

/-- Put one cell in front, pushed through the runs whose word ends with it. -/
def push (a : Bool) : List Item → List Item
  | [] => [.c a]
  | .c b :: s => .c a :: .c b :: s
  | .r w v k :: s =>
    if w = w.dropLast ++ [a] then strict w.dropLast fun w => .r (a :: w) v k :: push a s
    else .c a :: .r w v k :: s

theorem push_den (x y p : Nat) (T : Tape) (a : Bool) : ∀ s, den x y p T (push a s) = cons a (den x y p T s)
  | [] => rfl
  | .c _ :: _ => rfl
  | .r w v k :: s => by
    unfold push
    split
    · rename_i h
      have e := rep_rotate (var x y p v + k) [a] w (a :: w.dropLast) (congrArg (List.cons a) h) (den x y p T s)
      rw [strict_eq]
      show rep _ _ (den x y p T (push a s)) = _
      rw [push_den x y p T a s]; exact e.symm
    · rfl

def pushW (w : List Bool) (s : List Item) : List Item := w.foldr push s

theorem pushW_den (x y p : Nat) (T : Tape) (w : List Bool) (s : List Item) :
    den x y p T (pushW w s) = app w (den x y p T s) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact (push_den x y p T a _).trans (congrArg (cons a) ih)

def pushN (w : List Bool) (s : List Item) : Nat → List Item
  | 0 => s
  | n + 1 => pushW w (pushN w s n)

theorem pushN_den (x y p : Nat) (T : Tape) (w : List Bool) (s : List Item) :
    ∀ n, den x y p T (pushN w s n) = rep n w (den x y p T s)
  | 0 => rfl
  | n + 1 => (pushW_den x y p T w _).trans (congrArg (app w) (pushN_den x y p T w s n))

def nf : List Item → List Item
  | [] => []
  | .c a :: s => push a (nf s)
  | .r w 0 a :: s => pushN w (nf s) a
  | .r w (v + 1) a :: s => .r w (v + 1) 0 :: pushN w (nf s) a

theorem nf_den (x y p : Nat) (T : Tape) : ∀ s, den x y p T (nf s) = den x y p T s
  | [] => rfl
  | .c a :: s => (push_den x y p T a _).trans (congrArg (cons a) (nf_den x y p T s))
  | .r w 0 a :: s => by
    show den x y p T (pushN w (nf s) a) = rep (0 + a) w _
    rw [pushN_den, nf_den x y p T s, Nat.zero_add]
  | .r w (v + 1) a :: s => by
    show rep _ w (den x y p T (pushN w (nf s) a)) = rep (_ + a) w _
    rw [pushN_den, nf_den x y p T s]; exact (rep_add _ a w _).symm

/-- After `n.1` moves and `n.2` ordinary steps from `c` the tape is that of `d`. -/
def check (n : Nat × Nat) (c d : Sym Q) : Bool :=
  let e := plains (δ := δ) n.2 (go (δ := δ) n.1 c)
  decide (e.q = d.q) && decide (nf e.l = nf d.l) && decide (nf e.r = nf d.r)

theorem check_sound {n : Nat × Nat} {c d : Sym Q} (h : check (δ := δ) n c d = true) (x y p : Nat) (L R : Tape) :
    Reach δ (c.cfg x y p L R) (d.cfg x y p L R) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ((go_reach x y p L R n.1 c).trans (plains_reach x y p L R n.2 _)).trans (.of_eq ?_)
  simp only [Sym.cfg]
  rw [← nf_den x y p L (plains n.2 (go n.1 c)).l, ← nf_den x y p R (plains n.2 (go n.1 c)).r, h.1.1, h.1.2, h.2, nf_den, nf_den]

/-! ## Rules with blank tape on the left -/

theorem den_app (x y p : Nat) (T : Tape) (t : List Item) : ∀ s, den x y p T (s ++ t) = den x y p (den x y p T t) s
  | [] => rfl
  | .c a :: s => congrArg (cons a) (den_app x y p T t s)
  | .r w v a :: s => congrArg (rep (var x y p v + a) w) (den_app x y p T t s)

theorem den_zeros (x y p n : Nat) : den x y p blank (cs (List.replicate n false)) = blank := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (cons false) ih).trans cons_false_blank

/-- A rule with blank tape behind the left side: `i` and `j` blank cells are written out for the run. -/
theorem rule {n : Nat × Nat} {i j : Nat} {l r l' r' : List Item} {q q' : Q}
    (h : check (δ := δ) n ⟨l ++ cs (List.replicate i false), r, q⟩ ⟨l' ++ cs (List.replicate j false), r', q'⟩ = true)
    (x y p : Nat) (R : Tape) :
    Reach δ ⟨den x y p blank l, den x y p R r, q⟩ ⟨den x y p blank l', den x y p R r', q'⟩ := by
  have k := check_sound h x y p blank R
  simp only [Sym.cfg, den_app, den_zeros] at k
  exact k

end SymRun
