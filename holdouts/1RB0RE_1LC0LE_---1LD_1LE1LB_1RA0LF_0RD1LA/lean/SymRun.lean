import TM

/-!
# A small checked runner for rules with counts

A side of the tape is a list of single cells and of runs `w^(v+a)`, where `v` is 0 or one of the two variables `x`, `y` and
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

/-- A cell, or the word `w` repeated `v + a` times (`v`: 0 for no variable, 1 for x, 2 for y). -/
inductive Item where
  | c (a : Bool)
  | r (w : List Bool) (v a : Nat)
  deriving DecidableEq

/-- The value of a variable. -/
def var (x y : Nat) : Nat → Nat
  | 0 => 0
  | 1 => x
  | _ => y

/-- The tape a side stands for, in front of `T`. -/
def den (x y : Nat) (T : Tape) : List Item → Tape
  | [] => T
  | .c a :: s => cons a (den x y T s)
  | .r w v a :: s => rep (var x y v + a) w (den x y T s)

/-- Single cells. -/
def cs (w : List Bool) : List Item := w.map .c

theorem den_cs (x y : Nat) (T : Tape) (w : List Bool) (s : List Item) :
    den x y T (cs w ++ s) = app w (den x y T s) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (cons a) ih

/-! ## Moves -/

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
  | n + 1, .c a :: s => (a :: (lead n s).1, (lead n s).2)
  | _, s => ([], s)

theorem lead_den (x y : Nat) (T : Tape) : ∀ (n : Nat) (s : List Item),
    den x y T s = app (lead n s).1 (den x y T (lead n s).2)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, .r .. :: _ => rfl
  | n + 1, .c a :: s => congrArg (cons a) (lead_den x y T n s)

/-- What crosses one copy of `w` to the right with `u` behind the head: the word left behind. -/
def oneR (q : Q) (u w : List Bool) : Option (List Bool) :=
  let c := cells (δ := δ) 200 (u, w, q)
  if c.2.1 = [] ∧ c.2.2 = q ∧ c.1 = u ++ c.1.drop u.length then some (c.1.drop u.length) else none

def oneL (q : Q) (u w : List Bool) : Option (List Bool) :=
  let c := cells (δ := δ) 200 (w, u, q)
  if c.1 = [] ∧ c.2.2 = q ∧ c.2.1 = u ++ c.2.1.drop u.length then some (c.2.1.drop u.length) else none

theorem oneR_spec {q : Q} {u w v : List Bool} (h : oneR (δ := δ) q u w = some v) (L R : Tape) :
    Reach δ ⟨app u L, app w R, q⟩ ⟨app (u ++ v) L, R, q⟩ := by
  have k := cells_reach (δ := δ) 200 (u, w, q) L R
  unfold oneR at h
  dsimp only at h
  split at h
  · rename_i e
    cases h
    rw [e.1, e.2.1, e.2.2] at k
    exact k
  · cases h

theorem oneL_spec {q : Q} {u w v : List Bool} (h : oneL (δ := δ) q u w = some v) (L R : Tape) :
    Reach δ ⟨app w L, app u R, q⟩ ⟨L, app (u ++ v) R, q⟩ := by
  have k := cells_reach (δ := δ) 200 (w, u, q) L R
  unfold oneL at h
  dsimp only at h
  split at h
  · rename_i e
    cases h
    rw [e.1, e.2.1, e.2.2] at k
    exact k
  · cases h

/-- A configuration with known sides. -/
structure Sym (Q : Type) where
  l : List Item
  r : List Item
  q : Q

def Sym.cfg (c : Sym Q) (x y : Nat) (L R : Tape) : Cfg Q := ⟨den x y L c.l, den x y R c.r, c.q⟩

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

theorem crossR_reach (x y : Nat) (L R : Tape) (l : List Item) (w : List Bool) (v a : Nat) (r : List Item) (q : Q)
    (d : Sym Q) : ∀ n, crossR (δ := δ) l w v a r q n = some d →
      Reach δ (Sym.cfg ⟨l, .r w v a :: r, q⟩ x y L R) (d.cfg x y L R)
  | 0, h => by
    unfold crossR at h
    cases e : oneR (δ := δ) q [] w with
    | none => rw [e] at h; cases h
    | some z =>
      rw [e] at h; cases h
      exact cross_r (u := []) (oneR_spec e) (var x y v + a) _ _
  | n + 1, h => by
    unfold crossR at h
    split at h
    · rename_i z e
      cases h
      have k := cross_r (oneR_spec e) (var x y v + a) (den x y L (lead (n + 1) l).2) (den x y R r)
      simp only [Sym.cfg, den_cs]
      rw [lead_den x y L (n + 1) l]
      exact k
    · exact crossR_reach x y L R l w v a r q d n h

theorem crossL_reach (x y : Nat) (L R : Tape) (w : List Bool) (v a : Nat) (l r : List Item) (q : Q)
    (d : Sym Q) : ∀ n, crossL (δ := δ) w v a l r q n = some d →
      Reach δ (Sym.cfg ⟨.r w v a :: l, r, q⟩ x y L R) (d.cfg x y L R)
  | 0, h => by cases h
  | n + 1, h => by
    unfold crossL at h
    split at h
    · rename_i z e
      cases h
      have k := cross_l (oneL_spec e) (var x y v + a) (den x y L l) (den x y R (lead (n + 1) r).2)
      simp only [Sym.cfg, den_cs]
      rw [lead_den x y R (n + 1) r]
      exact k
    · exact crossL_reach x y L R w v a l r q d n h

/-- Bring the first run of a side to the front: `x w^n = w'^n x`. -/
def front (s : List Item) : Option (List Bool × Nat × List Item) :=
  match lead 8 s with
  | (x, .r w (v + 1) 0 :: t) =>
    if x ++ w = (x ++ w).take w.length ++ x then some ((x ++ w).take w.length, v + 1, cs x ++ t) else none
  | _ => none

theorem front_den (x y : Nat) (T : Tape) {s t : List Item} {w : List Bool} {v : Nat} (h : front s = some (w, v, t)) :
    den x y T s = den x y T (.r w v 0 :: t) := by
  unfold front at h
  split at h
  · rename_i u w0 v0 t0 e
    split at h
    · rename_i g
      cases h
      rw [lead_den x y T 8 s, e]
      show app u (rep _ w0 _) = rep _ _ (den x y T (cs u ++ t0))
      rw [den_cs]
      exact rep_rotate _ u w0 _ g _
    · cases h
  · cases h

/-- Take one copy off the run at the front (or do nothing). -/
def unroll : List Item → List Item
  | .r w v (a + 1) :: s => cs w ++ .r w v a :: s
  | .r w 0 0 :: s => s
  | s => s

theorem unroll_den (x y : Nat) (T : Tape) (s : List Item) : den x y T (unroll s) = den x y T s := by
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

theorem plain_reach (x y : Nat) (L R : Tape) (c : Sym Q) :
    Reach δ (c.cfg x y L R) ((plain (δ := δ) c).cfg x y L R) := by
  unfold plain
  split
  · split
    · rename_i h; exact step_reach (by simp [Sym.cfg, den, step, h])
    · rename_i h; exact step_reach (by simp [Sym.cfg, den, step, h])
    · exact .of_eq (by simp only [Sym.cfg, unroll_den])
  · exact .of_eq (by simp only [Sym.cfg, unroll_den])

/-- Cross the first run on the right, or the first run on the left, if one of them is near and has only a variable. -/
def jump (c : Sym Q) : Option (Sym Q) :=
  match (front c.r).bind fun (w, v, r) => crossR (δ := δ) c.l w v 0 r c.q 9 with
  | some d => some d
  | none => (front c.l).bind fun (w, v, l) => crossL (δ := δ) w v 0 l c.r c.q 9

theorem jump_reach (x y : Nat) (L R : Tape) {c d : Sym Q} (h : jump (δ := δ) c = some d) :
    Reach δ (c.cfg x y L R) (d.cfg x y L R) := by
  unfold jump at h
  split at h
  · rename_i d' e
    cases h
    obtain ⟨⟨w, v, r⟩, hf, hc⟩ := Option.bind_eq_some_iff.1 e
    have k := crossR_reach x y L R c.l w v 0 r c.q d 9 hc
    unfold Sym.cfg at k ⊢
    rw [front_den x y R hf]; exact k
  · obtain ⟨⟨w, v, l⟩, hf, hc⟩ := Option.bind_eq_some_iff.1 h
    have k := crossL_reach x y L R w v 0 l c.r c.q d 9 hc
    unfold Sym.cfg at k ⊢
    rw [front_den x y L hf]; exact k

/-- One move. -/
def move (c : Sym Q) : Sym Q := (jump (δ := δ) c).getD (plain (δ := δ) c)

theorem move_reach (x y : Nat) (L R : Tape) (c : Sym Q) :
    Reach δ (c.cfg x y L R) ((move (δ := δ) c).cfg x y L R) := by
  unfold move
  cases h : jump (δ := δ) c with
  | none => exact plain_reach x y L R c
  | some d => exact jump_reach x y L R h

def go : Nat → Sym Q → Sym Q
  | 0, c => c
  | n + 1, c => go n (move (δ := δ) c)

theorem go_reach (x y : Nat) (L R : Tape) : ∀ (n : Nat) (c : Sym Q),
    Reach δ (c.cfg x y L R) ((go (δ := δ) n c).cfg x y L R)
  | 0, _ => .refl _
  | n + 1, c => .trans (move_reach x y L R c) (go_reach x y L R n _)

/-! ## One form for each side: cells are pushed away from the head through the runs -/

/-- Put one cell in front, pushed through the runs whose word ends with it. -/
def push (a : Bool) : List Item → List Item
  | .r w v k :: s =>
    if w = w.dropLast ++ [a] then .r (a :: w.dropLast) v k :: push a s else .c a :: .r w v k :: s
  | s => .c a :: s

theorem push_den (x y : Nat) (T : Tape) (a : Bool) : ∀ s, den x y T (push a s) = cons a (den x y T s)
  | [] => rfl
  | .c _ :: _ => rfl
  | .r w v k :: s => by
    unfold push
    split
    · rename_i h
      have e := rep_rotate (var x y v + k) [a] w (a :: w.dropLast) (congrArg (List.cons a) h) (den x y T s)
      show rep _ _ (den x y T (push a s)) = _
      rw [push_den x y T a s]; exact e.symm
    · rfl

def pushW (w : List Bool) (s : List Item) : List Item := w.foldr push s

theorem pushW_den (x y : Nat) (T : Tape) (w : List Bool) (s : List Item) :
    den x y T (pushW w s) = app w (den x y T s) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact (push_den x y T a _).trans (congrArg (cons a) ih)

def pushN (w : List Bool) (s : List Item) : Nat → List Item
  | 0 => s
  | n + 1 => pushW w (pushN w s n)

theorem pushN_den (x y : Nat) (T : Tape) (w : List Bool) (s : List Item) :
    ∀ n, den x y T (pushN w s n) = rep n w (den x y T s)
  | 0 => rfl
  | n + 1 => (pushW_den x y T w _).trans (congrArg (app w) (pushN_den x y T w s n))

def nf : List Item → List Item
  | [] => []
  | .c a :: s => push a (nf s)
  | .r w 0 a :: s => pushN w (nf s) a
  | .r w (v + 1) a :: s => .r w (v + 1) 0 :: pushN w (nf s) a

theorem nf_den (x y : Nat) (T : Tape) : ∀ s, den x y T (nf s) = den x y T s
  | [] => rfl
  | .c a :: s => (push_den x y T a _).trans (congrArg (cons a) (nf_den x y T s))
  | .r w 0 a :: s => by
    show den x y T (pushN w (nf s) a) = rep (0 + a) w _
    rw [pushN_den, nf_den x y T s, Nat.zero_add]
  | .r w (v + 1) a :: s => by
    show rep _ w (den x y T (pushN w (nf s) a)) = rep (_ + a) w _
    rw [pushN_den, nf_den x y T s]; exact (rep_add _ a w _).symm

/-- After `n` moves from `c` the tape is that of `d`. -/
def check (n : Nat) (c d : Sym Q) : Bool :=
  let e := go (δ := δ) n c
  decide (e.q = d.q) && decide (nf e.l = nf d.l) && decide (nf e.r = nf d.r)

theorem check_sound {n : Nat} {c d : Sym Q} (h : check (δ := δ) n c d = true) (x y : Nat) (L R : Tape) :
    Reach δ (c.cfg x y L R) (d.cfg x y L R) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine (go_reach x y L R n c).trans (.of_eq ?_)
  simp only [Sym.cfg]
  rw [← nf_den x y L (go n c).l, ← nf_den x y R (go n c).r, h.1.1, h.1.2, h.2, nf_den, nf_den]

/-! ## Rules with blank tape on the left -/

theorem den_app (x y : Nat) (T : Tape) (t : List Item) : ∀ s, den x y T (s ++ t) = den x y (den x y T t) s
  | [] => rfl
  | .c a :: s => congrArg (cons a) (den_app x y T t s)
  | .r w v a :: s => congrArg (rep (var x y v + a) w) (den_app x y T t s)

theorem den_zeros (x y n : Nat) : den x y blank (cs (List.replicate n false)) = blank := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (cons false) ih).trans cons_false_blank

/-- A rule with blank tape behind the left side: `i` and `j` blank cells are written out for the run. -/
theorem rule {n i j : Nat} {l r l' r' : List Item} {q q' : Q}
    (h : check (δ := δ) n ⟨l ++ cs (List.replicate i false), r, q⟩ ⟨l' ++ cs (List.replicate j false), r', q'⟩ = true)
    (x y : Nat) (R : Tape) :
    Reach δ ⟨den x y blank l, den x y R r, q⟩ ⟨den x y blank l', den x y R r', q'⟩ := by
  have k := check_sound h x y blank R
  simp only [Sym.cfg, den_app, den_zeros] at k
  exact k

end SymRun
