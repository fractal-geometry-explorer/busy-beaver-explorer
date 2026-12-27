import Game
import TM.RSim

/-!
# A proved fast simulator for the game on two lists

The lists of `Game.lean` are kept as runs of equal numbers, and the lengths of the runs are linear forms `a + b x + c y`
(`TM.RS.Lin`), so that one run of the simulator can stand for a whole family of positions.

* `single_ok`: one move.
* `cross_ok`: a whole run is crossed at once, in four cases: a run of 8 to the right (it becomes 10s on the left), a run of
  0 to the right (2s), a run of 10 to the left (8s), a run of 2 to the left (0s).
* `jump_ok`: if the family goes over into itself with `x` one larger and `y` one smaller, `y` such periods are done at once.
* `go_ok`: what the loop `go` counts are moves of the game; every move is a machine step or more.

How the loop looks for periods needs no proof: a bad guess only fails.
-/

namespace H21851

open TM TM.RS

/-! ## Lists of runs -/

section Lists
variable {α : Type} [DecidableEq α]

/-- The list that is meant. -/
def dn (v : Nat × Nat) : List (α × Lin) → List α
  | [] => []
  | (x, n) :: s => List.replicate (n.ev v) x ++ dn v s

/-- `n` more entries `x` in front. -/
def push (x : α) (n : Lin) : List (α × Lin) → List (α × Lin)
  | [] => [(x, n)]
  | (y, m) :: s => if x = y then (y, m.add n) :: s else (x, n) :: (y, m) :: s

theorem dn_push (v : Nat × Nat) (x : α) (n : Lin) (s : List (α × Lin)) :
    dn v (push x n s) = List.replicate (n.ev v) x ++ dn v s := by
  cases s with
  | nil => rfl
  | cons p s =>
    obtain ⟨y, m⟩ := p
    simp only [push]
    split
    · next h => subst h; simp only [dn, Lin.ev_add, Nat.add_comm (m.ev v), ← List.replicate_append_replicate, List.append_assoc]
    · rfl

@[simp] theorem dn_push1 (v : Nat × Nat) (x : α) (s : List (α × Lin)) : dn v (push x (Lin.k 1) s) = x :: dn v s := by
  simp [dn_push]

/-- The first entry taken off; `none` if the first run may be empty. -/
def pop : List (α × Lin) → Option (α × List (α × Lin))
  | [] => none
  | (x, n) :: s => if 1 ≤ n.a then some (x, if n.pred.isZero then s else (x, n.pred) :: s) else none

omit [DecidableEq α] in
theorem dn_pop (v : Nat × Nat) {s s' : List (α × Lin)} {x : α} (h : pop s = some (x, s')) : dn v s = x :: dn v s' := by
  cases s with
  | nil => cases h
  | cons p s =>
    obtain ⟨y, n⟩ := p
    simp only [pop] at h
    split at h
    · next h1 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [dn, Lin.ev_pred v n h1, List.replicate_succ, List.cons_append]
      split
      · next h2 => simp [Lin.ev_of_isZero v h2]
      · rfl
    · cases h

end Lists

/-! ## Families of positions and one move -/

/-- A position with runs: `b u L R e` as in `Pos`. -/
structure G where
  b : Bool
  u : Nat
  L : List (Nat × Lin)
  R : List ((Nat × Nat) × Lin)
  e : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The position that is meant. -/
def G.dn (v : Nat × Nat) (g : G) : Pos := ⟨g.b, g.u, H21851.dn v g.L, H21851.dn v g.R, g.e⟩

/-- `turn` of `Game.lean`. -/
def turnG (m : Nat) (L : List (Nat × Lin)) (R : List ((Nat × Nat) × Lin)) (e : Nat) : Option G :=
  match L with
  | [] => some ⟨true, 0, [], push (0, m) (Lin.k 1) R, e⟩
  | _ => match pop L with
    | none => none
    | some (a, L') => some ⟨true, a, L', push (0, m) (Lin.k 1) R, e⟩

theorem turnG_ok (v : Nat × Nat) {m : Nat} {L R e g} (h : turnG m L R e = some g) :
    g.dn v = turn m (dn v L) (dn v R) e := by
  unfold turnG at h
  split at h
  · cases h; simp [G.dn, turn, dn]
  · split at h
    · cases h
    · next h1 => cases h; simp [G.dn, turn, dn_pop v h1]

/-- `mark` of `Game.lean`. -/
def markG (m : Nat) (L : List (Nat × Lin)) (e : Nat) (R : List ((Nat × Nat) × Lin)) : Option G :=
  match R with
  | [] => turnG m L [] (e + 1)
  | _ => match pop R with
    | none => none
    | some ((p, j), R') => turnG m L (push (p + 1, j) (Lin.k 1) R') e

theorem markG_ok (v : Nat × Nat) {m : Nat} {L R e g} (h : markG m L e R = some g) :
    g.dn v = mark m (dn v L) e (dn v R) := by
  unfold markG at h
  split at h
  · rw [turnG_ok v h]; rfl
  · split at h
    · cases h
    · next h1 => rw [turnG_ok v h]; simp [dn_pop v h1, mark]

/-- One move at the segment `(p, j)`, with `R` behind it. -/
def moveG (b : Bool) (u : Nat) (L : List (Nat × Lin)) (p j : Nat) (R : List ((Nat × Nat) × Lin)) (e : Nat) : Option G :=
  match b, p, j with
  | true, 0, 0 => some ⟨false, u + 3, L, R, e⟩
  | true, 0, 1 => some ⟨false, 1, push (u + 2) (Lin.k 1) L, R, e⟩
  | true, 0, 2 => some ⟨false, 1, push 0 (Lin.k 1) (push (u + 2) (Lin.k 1) L), R, e⟩
  | true, 0, m + 3 => turnG (u + 1) L (push (0, m) (Lin.k 1) R) e
  | true, _ + 1, _ => none
  | false, 0, 0 => markG u L e R
  | false, 0, 1 => some ⟨false, u + 4, L, R, e⟩
  | false, 0, 2 => some ⟨false, 1, push (u + 3) (Lin.k 1) L, R, e⟩
  | false, 0, 3 => some ⟨false, 1, push 0 (Lin.k 1) (push (u + 3) (Lin.k 1) L), R, e⟩
  | false, 0, j + 4 => turnG (u + 2) L (push (0, j) (Lin.k 1) R) e
  | false, 1, 0 => some ⟨false, 1, push 0 (Lin.k 1) (push (u + 1) (Lin.k 1) L), R, e⟩
  | false, 1, j + 1 => turnG u L (push (0, j) (Lin.k 1) R) e
  | false, 2, j + 1 => some ⟨true, 0, push 0 (Lin.k 1) (push (u + 1) (Lin.k 1) L), push (0, j) (Lin.k 1) R, e⟩
  | false, _ + 2, _ => none

theorem moveG_ok (v : Nat × Nat) {b u L p j R e g} (h : moveG b u L p j R e = some g) :
    next ⟨b, u, dn v L, (p, j) :: dn v R, e⟩ = some (g.dn v) := by
  unfold moveG at h
  split at h <;>
    first
    | cases h; done
    | (cases h; simp [next, G.dn, zeros]; done)
    | (simp only [next, turnG_ok v h, dn_push1]; done)
    | (simp only [next, markG_ok v h]; done)

/-- One move. -/
def single (g : G) : Option G :=
  match g.R with
  | [] => match g.b, g.e with
    | true, 0 => turnG (g.u + 1) g.L [] 0
    | false, 0 => turnG (g.u + 2) g.L [] 0
    | false, 1 => turnG g.u g.L [] 0
    | false, 2 => some ⟨true, 0, push 0 (Lin.k 1) (push (g.u + 1) (Lin.k 1) g.L), [], 0⟩
    | _, _ => none
  | _ => match pop g.R with
    | none => none
    | some ((p, j), R) => moveG g.b g.u g.L p j R g.e

/-- `g` goes over into `g'` in `s` moves, for all values of the variables. -/
def OKG (g g' : G) (s : Lin) : Prop := ∀ v, moves (s.ev v) (g.dn v) = some (g'.dn v)

theorem moves_add (m n : Nat) {g g' g'' : Pos} (h : moves m g = some g') (h' : moves n g' = some g'') :
    moves (m + n) g = some g'' := by
  induction m generalizing g with
  | zero => cases h; rw [Nat.zero_add]; exact h'
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [moves] at h ⊢
    cases h1 : next g with
    | none => simp [h1] at h
    | some g1 => simp only [h1, Option.bind_some] at h ⊢; exact ih h

theorem OKG.trans {a b c : G} {s t : Lin} (h : OKG a b s) (h' : OKG b c t) : OKG a c (s.add t) := fun v => by
  rw [Lin.ev_add]; exact moves_add _ _ (h v) (h' v)

theorem single_ok {g g' : G} (h : single g = some g') : OKG g g' (Lin.k 1) := by
  intro v
  rw [Lin.ev_k]
  have h0 : ∀ p : Pos, moves 1 p = next p := fun p => by simp only [moves]; cases next p <;> rfl
  rw [h0]
  obtain ⟨b, u, L, R, e⟩ := g
  unfold single at h
  split at h
  · next hR =>
    simp only at hR h
    subst hR
    split at h
    · exact congrArg some (turnG_ok v h).symm
    · exact congrArg some (turnG_ok v h).symm
    · exact congrArg some (turnG_ok v h).symm
    · cases h; simp [G.dn, dn, next, zeros]
    · cases h
  · split at h
    · cases h
    · next h1 =>
      simp only at h1 h
      simp only [G.dn, dn_pop v h1]
      exact moveG_ok v h

/-! ## Crossing a run -/

/-- `n` times over. -/
theorem cross_n {f : Nat → Pos} {m : Nat} (h : ∀ i, moves m (f (i + 1)) = some (f i)) : ∀ n, moves (n * m) (f n) = some (f 0)
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
    rw [Nat.succ_mul, Nat.add_comm]
    exact moves_add _ _ (h n) (cross_n h n)

theorem rep_comm {α : Type} (n : Nat) (x : α) (s : List α) : List.replicate n x ++ x :: s = x :: (List.replicate n x ++ s) := by
  rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]

theorem cross8 (L : List Nat) (R : List (Nat × Nat)) (e n : Nat) :
    moves (n * 8) ⟨false, 1, 0 :: 4 :: L, List.replicate n (0, 8) ++ R, e⟩ =
      some ⟨false, 1, 0 :: 4 :: (List.replicate n 10 ++ L), R, e⟩ := by
  induction n generalizing L with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    refine moves_add 8 _ (g' := ⟨false, 1, 0 :: 4 :: 10 :: L, List.replicate n (0, 8) ++ R, e⟩) rfl ?_
    rw [ih (10 :: L), rep_comm]
    rfl

theorem cross0 (L : List Nat) (R : List (Nat × Nat)) (e n : Nat) :
    moves (n * 3) ⟨false, 1, 0 :: L, List.replicate (n * 2) (0, 0) ++ R, e⟩ =
      some ⟨false, 1, 0 :: (List.replicate (n * 2) 2 ++ L), R, e⟩ := by
  induction n generalizing L with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    refine moves_add 3 _ (g' := ⟨false, 1, 0 :: 2 :: 2 :: L, List.replicate (n * 2) (0, 0) ++ R, e⟩) ?_ ?_
    · rw [Nat.succ_mul]; rfl
    · rw [ih (2 :: 2 :: L), rep_comm, rep_comm, Nat.succ_mul]
      rfl

theorem cross10 (L : List Nat) (R : List (Nat × Nat)) (e n : Nat) :
    moves n ⟨true, 10, List.replicate n 10 ++ L, (0, 11) :: R, e⟩ =
      some ⟨true, 10, L, (0, 11) :: (List.replicate n (0, 8) ++ R), e⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm]
    refine moves_add 1 _ (g' := ⟨true, 10, List.replicate n 10 ++ L, (0, 11) :: (0, 8) :: R, e⟩) ?_ ?_
    · rw [Nat.add_comm]; rfl
    · rw [ih, rep_comm, Nat.add_comm 1 n]; rfl

theorem cross2 (L : List Nat) (R : List (Nat × Nat)) (e n : Nat) :
    moves n ⟨true, 2, List.replicate n 2 ++ L, (0, 3) :: R, e⟩ =
      some ⟨true, 2, L, (0, 3) :: (List.replicate n (0, 0) ++ R), e⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm]
    refine moves_add 1 _ (g' := ⟨true, 2, List.replicate n 2 ++ L, (0, 3) :: (0, 0) :: R, e⟩) ?_ ?_
    · rw [Nat.add_comm]; rfl
    · rw [ih, rep_comm, Nat.add_comm 1 n]; rfl

set_option maxRecDepth 20000 in
/-- What happens at the left end of the tape between two trips to the right. -/
theorem left_end (R : List (Nat × Nat)) (e : Nat) :
    moves 133 ⟨true, 6, [], (0, 7) :: (0, 0) :: (0, 0) :: (0, 6) :: (0, 12) :: R, e⟩ =
      some ⟨false, 1, [0, 4, 14, 8, 6, 0, 4, 6], (0, 8) :: R, e⟩ := rfl

/-- Cross a run if one of the four cases applies, or do the turn at the left end at once. -/
def cross (g : G) : Option (G × Lin) :=
  match g with
  | ⟨false, 1, (0, a) :: (4, b) :: L, ((0, 8), n) :: R, e⟩ =>
      if a = Lin.k 1 ∧ b = Lin.k 1 then some (⟨false, 1, (0, a) :: (4, b) :: push 10 n L, R, e⟩, n.mulc 8) else none
  | ⟨false, 1, (0, a) :: L, ((0, 0), n) :: R, e⟩ =>
      if a = Lin.k 1 ∧ n.b % 2 = 0 ∧ n.c % 2 = 0 ∧ 2 ≤ n.a then
        some (⟨false, 1, (0, a) :: push 2 ((n.divP 2).mulc 2) L,
          if n.a % 2 = 0 then R else ((0, 0), Lin.k (n.a % 2)) :: R, e⟩, (n.divP 2).mulc 3) else none
  | ⟨true, 10, (10, n) :: L, ((0, 11), a) :: R, e⟩ =>
      if a = Lin.k 1 then some (⟨true, 10, L, ((0, 11), a) :: push (0, 8) n R, e⟩, n) else none
  | ⟨true, 2, (2, n) :: L, ((0, 3), a) :: R, e⟩ =>
      if a = Lin.k 1 then some (⟨true, 2, L, ((0, 3), a) :: push (0, 0) n R, e⟩, n) else none
  | ⟨true, 6, [], ((0, 7), a) :: ((0, 0), b) :: ((0, 6), c) :: ((0, 12), d) :: R, e⟩ =>
      if a = Lin.k 1 ∧ b = Lin.k 2 ∧ c = Lin.k 1 ∧ d = Lin.k 1 then
        some (⟨false, 1, [(0, Lin.k 1), (4, Lin.k 1), (14, Lin.k 1), (8, Lin.k 1), (6, Lin.k 1), (0, Lin.k 1), (4, Lin.k 1),
          (6, Lin.k 1)], push (0, 8) (Lin.k 1) R, e⟩, Lin.k 133) else none
  | _ => none

theorem cross_ok {g g' : G} {s : Lin} (h : cross g = some (g', s)) : OKG g g' s := by
  intro v
  unfold cross at h
  split at h
  · split at h
    · next h1 =>
      obtain ⟨rfl, rfl⟩ := h1; cases h
      simpa [G.dn, dn, dn_push, Lin.ev_mulc] using cross8 _ _ _ _
    · cases h
  · split at h
    · next n R e h1 =>
      obtain ⟨rfl, hb, hc, _⟩ := h1; cases h
      have hn := Lin.ev_divP v n 2 hb hc
      have hR : dn v (if n.a % 2 = 0 then R else ((0, 0), Lin.k (n.a % 2)) :: R) =
          List.replicate (n.a % 2) (0, 0) ++ dn v R := by
        split
        · next h2 => rw [h2]; rfl
        · simp [dn]
      simp only [G.dn, dn, dn_push, hR, Lin.ev_mulc, Lin.ev_k, hn, ← List.replicate_append_replicate, List.append_assoc]
      exact cross0 _ _ _ _
    · cases h
  · split at h
    · next h1 => subst h1; cases h; simpa [G.dn, dn, dn_push] using cross10 _ _ _ _
    · cases h
  · split at h
    · next h1 => subst h1; cases h; simpa [G.dn, dn, dn_push] using cross2 _ _ _ _
    · cases h
  · split at h
    · next h1 =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; cases h
      simp only [G.dn, dn, Lin.ev_k, dn_push1]
      exact left_end _ _
    · cases h
  · cases h

/-! ## A run up to the next record on the left -/

/-- The moments that are compared: the head back from the right end, at the left end of the tape. -/
def sample (g : G) : Bool :=
  match g with
  | ⟨true, 6, [], ((0, 7), _) :: _, _⟩ => true
  | _ => false

/-- Go on to the next sample; the moves so far are in `s`. -/
def toSample : Nat → G → Lin → Option (G × Lin)
  | 0, _, _ => none
  | f + 1, g, s =>
    match cross g with
    | some (g', t) => toSample f g' (s.add t)
    | none => match single g with
      | none => none
      | some g' => if sample g' then some (g', s.add (Lin.k 1)) else toSample f g' (s.add (Lin.k 1))

theorem toSample_ok (f : Nat) : ∀ {g0 g g' : G} {s s' : Lin}, OKG g0 g s → toSample f g s = some (g', s') → OKG g0 g' s' := by
  induction f with
  | zero => intro g0 g g' s s' _ h; cases h
  | succ f ih =>
    intro g0 g g' s s' h0 h
    simp only [toSample] at h
    split at h
    · next h1 => exact ih (h0.trans (cross_ok h1)) h
    · split at h
      · cases h
      · next h1 =>
        split at h
        · cases h; exact h0.trans (single_ok h1)
        · exact ih (h0.trans (single_ok h1)) h

/-- Enough moves for one trip. -/
def FUEL : Nat := 10000000

/-- `P` samples further. -/
def samples : Nat → G → Lin → Option (G × Lin)
  | 0, g, s => some (g, s)
  | P + 1, g, s => match toSample FUEL g s with
    | none => none
    | some (g', s') => samples P g' s'

theorem samples_ok (P : Nat) : ∀ {g0 g g' : G} {s s' : Lin}, OKG g0 g s → samples P g s = some (g', s') → OKG g0 g' s' := by
  induction P with
  | zero => intro g0 g g' s s' h0 h; cases h; exact h0
  | succ P ih =>
    intro g0 g g' s s' h0 h
    simp only [samples] at h
    split at h
    · cases h
    · next h1 => exact ih (toSample_ok FUEL h0 h1) h

theorem OKG.refl (g : G) : OKG g g (Lin.k 0) := fun v => by rw [Lin.ev_k]; rfl

/-! ## Jumps -/

section
variable {α : Type}

def shiftL (s : List (α × Lin)) : List (α × Lin) := s.map fun p => (p.1, p.2.shift)
def shiftOKL (s : List (α × Lin)) : Bool := s.all fun p => decide (p.2.c ≤ p.2.a + p.2.b)
def instL (v : Nat × Nat) (s : List (α × Lin)) : List (α × Lin) := s.map fun p => (p.1, p.2.inst v)

theorem dn_shiftL (x y : Nat) (s : List (α × Lin)) (h : shiftOKL s = true) : dn (x, y + 1) (shiftL s) = dn (x + 1, y) s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [shiftOKL, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih h.2
    simp only [shiftL] at this
    simp only [shiftL, List.map_cons, dn, Lin.ev_shift x y _ h.1, this]

theorem dn_instL (v w : Nat × Nat) (s : List (α × Lin)) : dn w (instL v s) = dn v s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [instL] at ih
    simp only [instL, List.map_cons, dn, Lin.ev_inst, ih]
end

def G.shift (g : G) : G := { g with L := shiftL g.L, R := shiftL g.R }
def G.inst (v : Nat × Nat) (g : G) : G := { g with L := instL v g.L, R := instL v g.R }

theorem jump_ok {T : G} {s : Lin} (hT : OKG T T.shift s) (hL : shiftOKL T.L = true) (hR : shiftOKL T.R = true) :
    ∀ (y x : Nat), moves (sumS s x y) (T.dn (x, y)) = some (T.dn (x + y, 0))
  | 0, x => by simp [sumS, moves]
  | y + 1, x => by
    have h1 := hT (x, y + 1)
    have h3 : T.shift.dn (x, y + 1) = T.dn (x + 1, y) := by simp only [G.shift, G.dn, dn_shiftL x y _ hL, dn_shiftL x y _ hR]
    rw [h3] at h1
    have h2 := jump_ok hT hL hR y (x + 1)
    rw [show x + 1 + y = x + (y + 1) by omega] at h2
    exact moves_add _ _ h1 h2

/-- `J` periods of `P` samples from `T` at `(0, J)`, checked. -/
def tryJump (P J : Nat) (g T : G) : Option (G × Nat) :=
  if T.inst (0, J) = g ∧ shiftOKL T.L = true ∧ shiftOKL T.R = true then
    match samples P T (Lin.k 0) with
    | none => none
    | some (T', s) => if T' = T.shift then some (T.inst (J, 0), sumS0 s J) else none
  else none

/-- For families without variables. -/
def v0 : Nat × Nat := (0, 0)

theorem G.dn_inst (v w : Nat × Nat) (g : G) : (g.inst v).dn w = g.dn v := by simp only [G.inst, G.dn, dn_instL]

theorem tryJump_ok {P J : Nat} {g T g' : G} {n : Nat} (h : tryJump P J g T = some (g', n)) :
    moves n (g.dn v0) = some (g'.dn v0) := by
  unfold tryJump at h
  split at h
  · next h1 =>
    obtain ⟨h1, hL, hR⟩ := h1
    split at h
    · cases h
    · next h2 =>
      split at h
      · next h3 =>
        subst h3; cases h
        have := jump_ok (samples_ok P (OKG.refl T) h2) hL hR J 0
        rw [← h1, G.dn_inst, G.dn_inst, sumS0_eq, this, Nat.zero_add]
      · cases h
  · cases h

/-! ## The loop -/

/-- The lengths of the runs. -/
def lens (g : G) : List Nat := g.R.map fun p => p.2.a

def sameWords (g h : G) : Bool := g.L.isEmpty && h.L.isEmpty && g.e == h.e && g.R.length == h.R.length &&
  (g.R.zip h.R).all fun p => decide (p.1.1 = p.2.1)

/-- The family with the changes `new - old` per period, and how many periods fit. -/
def guess (MARGIN mul : Nat) (new old : G) : Nat × G := Id.run do
  let ds := (lens new).zip (lens old)
  let mut J : Option Nat := none
  for (a, b) in ds do
    if a < b then
      let d := (b - a) * mul
      let j := (a - MARGIN - d) / d
      J := match J with
        | none => some j
        | some i => some (min i j)
  let j := J.getD 0
  let R := (new.R.zip ds).map fun (p, (a, b)) =>
    if a < b then (p.1, (⟨a - (b - a) * mul * j, 0, (b - a) * mul⟩ : Lin)) else (p.1, ⟨a, (a - b) * mul, 0⟩)
  return (j, { new with R := R })

/-- Zeros left in a run that shrinks, beyond one period, when a jump ends. -/
def MARGIN : Nat := 2

/-- A jump to try from the newest sample: samples in a period, number of periods, family. -/
def propose (hist : List G) : Option (Nat × Nat × G) := do
  let g ← hist.head?
  let g1 ← hist[1]?
  let g10 ← hist[10]?
  let g11 ← hist[11]?
  if !(sameWords g g10 && sameWords g1 g11) then none
  let (J, T) := guess MARGIN 1 g g10
  if J < 2 then none
  if (guess MARGIN 1 g1 g11).2.R.map (fun p => (p.2.b, p.2.c)) != T.R.map (fun p => (p.2.b, p.2.c)) then none
  if T.R.all (fun p => p.1 != (0, 0) || (p.2.b % 2 == 0 && p.2.c % 2 == 0)) then return (10, J, T)
  else
    let (J, T) := guess MARGIN 2 g g10
    if J < 1 then none
    return (20, J, T)

/-- Try it. -/
def leap (hist : List G) (g : G) : Option (G × Nat) :=
  match propose hist with
  | none => none
  | some (P, J, T) => tryJump P J g T

/-- Samples and jumps until `target` moves are made; the number of moves made. -/
def go (target : Nat) : Nat → List G → G → Nat → Nat
  | 0, _, _, n => n
  | f + 1, hist, g, n =>
    if target ≤ n then n else
    match leap (g :: hist) g with
    | some (g', m) => go target f [] g' (n + m)
    | none => match toSample FUEL g (Lin.k 0) with
      | none => n
      | some (g', s) => go target f (g :: hist.take 11) g' (n + s.ev v0)

theorem go_ok (target : Nat) {p : Pos} (f : Nat) : ∀ {hist : List G} {g : G} {n : Nat}, moves n p = some (g.dn v0) →
    ∃ q, moves (go target f hist g n) p = some q := by
  induction f with
  | zero => intro hist g n h; exact ⟨_, h⟩
  | succ f ih =>
    intro hist g n h
    simp only [go]
    split
    · exact ⟨_, h⟩
    · split
      · next h1 =>
        refine ih (moves_add _ _ h ?_)
        unfold leap at h1
        split at h1
        · cases h1
        · exact tryJump_ok h1
      · split
        · exact ⟨_, h⟩
        · next h1 => exact ih (moves_add _ _ h (toSample_ok FUEL (OKG.refl g) h1 v0))

/-- A start position as a family. -/
def g0 (j : Nat) : G := ⟨true, 0, [], [((0, j), Lin.k 1)], 0⟩

/-- Enough rounds of the loop. -/
def FUELGO : Nat := 1000000000

/-- The moves that the loop makes on the way to `N`, from the segments `j end`. -/
def count (j N : Nat) : Nat := go N FUELGO [] (g0 j) 0

/-- If the loop gets to `N`, the machine makes `N` steps from the start position without halting. -/
theorem count_ok (j N : Nat) (h : N ≤ count j N) : ∃ c, steps N (⟨true, 0, [], [(0, j)], 0⟩ : Pos).cfg = some c := by
  obtain ⟨q, hq⟩ := go_ok N FUELGO (hist := []) (g := g0 j) (n := 0) (p := ⟨true, 0, [], [(0, j)], 0⟩) rfl
  obtain ⟨m, hm, h2⟩ := moves_reach _ _ _ hq
  have e : m = N + (m - N) := by unfold count at h; omega
  rw [e] at h2
  exact steps_le trans h2

/-- The run from blank tape gets to such a position after `k` steps. -/
theorem from_blank {k j N : Nat} {q : St} (h0 : steps k (TM.blankCfg q) = some (⟨true, 0, [], [(0, j)], 0⟩ : Pos).cfg)
    (h : N ≤ count j N) : ∃ c, steps N (TM.blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := count_ok j N h
  have h1 := steps_seq trans h0 hc
  rw [Nat.add_comm] at h1
  exact steps_le trans h1

/-! ## The twin -/

/-- The table of `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`: this one with other names of the states. -/
def transT : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .D)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .D)
  | .C, false => some (false, .L, .E)
  | .C, true => some (true, .R, .D)
  | .D, false => some (true, .R, .A)
  | .D, true => some (false, .R, .B)
  | .E, false => none
  | .E, true => some (true, .L, .F)
  | .F, false => some (true, .R, .A)
  | .F, true => some (false, .L, .F)

/-- The names used here for the states of the twin. -/
def nameT : St → St
  | .A => .B | .B => .C | .C => .D | .D => .A | .E => .E | .F => .F

def imgT (c : Config) : Config := ⟨c.l, c.r, nameT c.st⟩

theorem stepT (c : Config) : TM.step trans (imgT c) = (TM.step transT c).map imgT := by
  obtain ⟨l, r, q⟩ := c
  cases q <;> cases h : r 0 <;> simp [TM.step, imgT, nameT, trans, transT, h]

theorem stepsT : ∀ n c, TM.steps trans n (imgT c) = (TM.steps transT n c).map imgT
  | 0, _ => rfl
  | n + 1, c => by
    simp only [TM.steps, stepT c]
    cases TM.step transT c with
    | none => rfl
    | some c' => exact stepsT n c'

/-- A run of this table from state B is a run of the twin from state A. -/
theorem runT {N : Nat} (h : ∃ c, steps N (TM.blankCfg .B) = some c) : ∃ c, TM.steps transT N (TM.blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  rw [H21851.steps, show TM.blankCfg St.B = imgT (TM.blankCfg .A) from rfl, stepsT] at h
  cases e : TM.steps transT N (TM.blankCfg .A) with
  | none => rw [e] at h; cases h
  | some c' => exact ⟨c', rfl⟩

/-- The two long runs, compiled with this module. -/
def longA : Nat := count 1 (10 ^ 5000)
def longT : Nat := count 0 (10 ^ 5000)

end H21851
