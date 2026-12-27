import Sweeps

/-!
# 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: the whole run as a game on block lengths

Four rules at the defect cover every sweep.  With the zone taken off, the tape left of it starts, nearest cell first,
with one of

    1 | 0 0 0 | 0 0 1 0 | 0 0 1 1 1 0 | 0 0 1 1 1 1

(`01` belongs to the block before it, and `00110` is a separator).  `trn_1`, `trn_000`, `trn_0010`, `trn_001110` give
the result of the first four for every first right block and every tape further left; the fifth is the only one at which
the machine could halt.  `sht` does the same for a zone of one block 0 or 1.

On top of the rules is a simulator (`next`, `go`) on lists of block lengths, proved exact:

* a tape is a list of items: a cell, a block `(10)^v`, or `n` equal blocks each behind a separator;
* `pairs`: a defect `1` moving through a block, any number of sweeps at once;
* `jump`: a row of `n` equal blocks.  `loc` runs the rules on **one** block of the row, with everything left of it
  unknown; if the defect comes out as it went in, the same happens at every block of the row, as long as the last block
  of the zone can pay;
* `edge`: the bursts of blocks 2 at the left end of the tape, any number at once.

`c` sweeps that leave `z` in the last block take at least `c (c + 2 z)` steps, which is what `go` adds up.
-/

namespace H3006

open TM

/-- `c` is reached from `a` in at least `k` steps. -/
def Rch (k : Nat) (a c : Config) : Prop := ∃ n, k ≤ n ∧ steps n a = some c

theorem Rch.seq {j k : Nat} {a c d : Config} (h : Rch j a c) (h' : Rch k c d) : Rch (j + k) a d := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, hm, h'⟩ := h'
  exact ⟨n + m, by omega, steps_seq trans h h'⟩

theorem Rch.refl (a : Config) : Rch 0 a a := ⟨0, Nat.le_refl _, rfl⟩

theorem Rch.le {j k : Nat} {a c : Config} (h : Rch k a c) (hj : j ≤ k) : Rch j a c := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, Nat.le_trans hj hn, h⟩

/-! ## The four rules -/

/-- Some number of steps makes the turn. -/
def Trn (y : Nat) (T T' : Tape) : Prop := ∃ n, Turn n y T T'

theorem blk_flip (y : Nat) (L : Tape) : cons false (rep y [true, false] L) = blk y (cons false L) := rotF y L

theorem trn_1 (y : Nat) (L : Tape) : Trn y (cons true L) (blk (y + 3) (cons false L)) :=
  ⟨_, fun R => turn1' (y + 2) L R⟩

theorem trn_000 (y : Nat) (L : Tape) :
    Trn y (app [false, false, false] L) (blk y (app sS (app [false, true, false, true] L))) := by
  refine ⟨2 * y + 18, fun R => ?_⟩
  have h0 : steps 17 ⟨app [false, false, false] L, cons true (rep (y + 2) [true, false] (cons true R)), .A⟩ =
      some ⟨cons false (cons true (cons true (cons false (app [false, true, false, true] L)))),
        rep y [true, false] (cons true R), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .E⟩ = some ⟨app [] (app [true, false] L), R, .E⟩ :=
    fun _ _ => rfl
  have h1 := cross_r trans c1 y (cons false (cons true (cons true (cons false (app [false, true, false, true] L)))))
    (cons true R)
  have h2 : ∀ X, steps 1 ⟨X, cons true R, .E⟩ = some ⟨cons false X, R, .D⟩ := fun _ => rfl
  have h := steps_seq trans h0 (steps_seq trans h1 (h2 _))
  rw [show ∀ X, app [] X = X from fun _ => rfl, blk_flip] at h
  exact steps_congr trans (by omega) h

theorem trn_0010 (y : Nat) (L : Tape) : Trn y (app [false, false, true, false] L) (blk (y + 5) L) := by
  have h := Turn.a010 0 y L
  rw [show 0 + y + 5 = y + 5 by omega] at h
  exact ⟨_, h⟩

/-- The signal crosses `001110` like three blocks. -/
theorem sig_001110 (L R : Tape) : steps 22 ⟨app [false, false, true, true, true, false] L, cons true R, .A⟩ =
    some ⟨L, cons true (rep 3 [true, false] R), .A⟩ := rfl

theorem trn_001110 {y : Nat} {L T' : Tape} (h : Trn (y + 3) L T') :
    Trn y (app [false, false, true, true, true, false] L) T' := by
  obtain ⟨n, h⟩ := h
  refine ⟨22 + n, fun R => steps_seq trans (sig_001110 L _) ?_⟩
  rw [← rep_add, show 3 + (y + 2) = y + 3 + 2 by omega]
  exact h R

/-- The signal crosses a block before the turn. -/
theorem trn_blk {y j : Nat} {L T' : Tape} (h : Trn (y + j) L T') : Trn y (blk j L) T' := by
  obtain ⟨n, h⟩ := h
  refine ⟨2 * j + n, fun R => steps_seq trans (across j L _) ?_⟩
  rw [← rep_add, show j + (y + 2) = y + j + 2 by omega]
  exact h R

/-- The signal crosses a separator before the turn, and `D` puts it back. -/
theorem trn_S {y : Nat} {L T' : Tape} (h : Trn 0 L T') : Trn y (app sS L) (blk y (app sS T')) := by
  obtain ⟨n, h⟩ := h
  exact ⟨_, fun R => steps_seq trans (sgad' L _) (steps_seq trans (h _) (dunit' y T' R))⟩

/-! ## Tapes as lists of items -/

/-- A piece of the tape: a cell, a block `(10)^v`, or `n` blocks `(10)^v`, each behind a separator. -/
inductive Item where
  | c (a : Bool)
  | b (v : Nat)
  | p (v n : Nat)
  deriving DecidableEq, Repr

open Item

/-- `n` blocks `v`, each behind a separator. -/
def row (v : Nat) : Nat → Tape → Tape
  | 0, T => T
  | n + 1, T => app sS (blk v (row v n T))

def den : List Item → Tape → Tape
  | [], T => T
  | c a :: R, T => cons a (den R T)
  | b v :: R, T => blk v (den R T)
  | p v n :: R, T => row v n (den R T)

theorem row_add (v m n : Nat) (T : Tape) : row v (m + n) T = row v m (row v n T) := by
  induction m with
  | zero => simp [row]
  | succ m ih => rw [show m + 1 + n = m + n + 1 by omega]; simp only [row, ih]

theorem den_append (A B : List Item) (T : Tape) : den (A ++ B) T = den A (den B T) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases a <;> simp only [List.cons_append, den, ih]

/-- A block, left out if it is empty. -/
def mkB : Nat → List Item → List Item
  | 0, R => R
  | v + 1, R => b (v + 1) :: R

/-- A row of blocks, left out if it is empty. -/
def mkP (v : Nat) : Nat → List Item → List Item
  | 0, R => R
  | n + 1, R => p v (n + 1) :: R

theorem den_mkB (v : Nat) (R : List Item) (T : Tape) : den (mkB v R) T = blk v (den R T) := by
  cases v <;> rfl

theorem den_mkP (v n : Nat) (R : List Item) (T : Tape) : den (mkP v n R) T = row v n (den R T) := by
  cases n <;> rfl

/-- The nearest cell and the rest. -/
def pop : List Item → Option (Bool × List Item)
  | [] => none
  | c a :: R => some (a, R)
  | b 0 :: R => pop R
  | b (v + 1) :: R => some (false, c true :: mkB v R)
  | p _ 0 :: R => pop R
  | p v (n + 1) :: R => some (false, c false :: c true :: c true :: c false :: mkB v (mkP v n R))

theorem pop_ok : ∀ {R R' : List Item} {a : Bool}, pop R = some (a, R') → ∀ T, den R T = cons a (den R' T)
  | c a :: R, R', a', h, T => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]; rfl
  | b 0 :: R, R', a', h, T => pop_ok (R := R) h T
  | b (v + 1) :: R, R', a', h, T => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]; simp only [den, den_mkB]; rfl
  | p _ 0 :: R, R', a', h, T => pop_ok (R := R) h T
  | p v (n + 1) :: R, R', a', h, T => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]; simp only [den, den_mkB, den_mkP]; rfl

/-- Take the cells `w` off the front. -/
def strip : List Bool → List Item → Option (List Item)
  | [], R => some R
  | a :: w, R => match pop R with
    | some (a', R') => if a' = a then strip w R' else none
    | none => none

theorem strip_ok : ∀ {w : List Bool} {R R' : List Item}, strip w R = some R' → ∀ T, den R T = app w (den R' T)
  | [], R, R', h, T => by simp only [strip, Option.some.injEq] at h; rw [h]; rfl
  | a :: w, R, R', h, T => by
    simp only [strip] at h
    split at h
    · next a' R1 e =>
      split at h
      · next ha => rw [pop_ok e, strip_ok h, ha]; rfl
      · cases h
    · cases h

/-- Rows of blocks of the zone, the row nearest to the defect first: the block lengths in order. -/
def ex : List (Nat × Nat) → List Nat
  | [] => []
  | (v, n) :: ds => List.replicate n v ++ ex ds

/-- Put a row in front. -/
def put (v n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if n = 0 then [] else [(v, n)]
  | (u, m) :: ds => if n = 0 then (u, m) :: ds else if u = v then (v, n + m) :: ds else (v, n) :: (u, m) :: ds

theorem ex_put (v n : Nat) (ds : List (Nat × Nat)) : ex (put v n ds) = List.replicate n v ++ ex ds := by
  cases ds with
  | nil => simp only [put]; split <;> simp_all [ex]
  | cons x ds =>
    obtain ⟨u, m⟩ := x
    simp only [put]
    split
    · simp_all [ex]
    · split
      · next h => simp only [ex, h, ← List.replicate_append_replicate, List.append_assoc]
      · simp only [ex]

def join : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ds => ds
  | (v, n) :: a, ds => put v n (join a ds)

theorem ex_join : ∀ a ds : List (Nat × Nat), ex (join a ds) = ex a ++ ex ds
  | [], ds => rfl
  | (v, n) :: a, ds => by simp only [join, ex_put, ex_join a ds, ex, List.append_assoc]

theorem sl_append : ∀ (a ds : List Nat) (T : Tape), sl (a ++ ds) T = sl ds (sl a T)
  | [], _, _ => rfl
  | _ :: a, ds, _ => sl_append a ds _

/-- A row of the tape, entered with the block `u`, joins the zone. -/
theorem sl_enter (v : Nat) : ∀ (n u : Nat) (T : Tape),
    blk u (row v (n + 1) T) = sl (List.replicate n v ++ [u]) (blk v T)
  | 0, u, T => rfl
  | n + 1, u, T => by
    have h := sl_enter v n u (app sS (blk v T))
    rw [show ∀ m : Nat, List.replicate (m + 1) v = v :: List.replicate m v from fun _ => rfl]
    show _ = sl (List.replicate n v ++ [u]) (blk v (app sS (blk v T)))
    rw [← h, show row v (n + 1 + 1) T = row v (n + 1) (row v 1 T) from row_add v (n + 1) 1 T]
    rfl

/-- Blocks and separators at the front go to the zone.  The result is the rows that join the zone, the new first block
and what is left. -/
def norm : Nat → List (Nat × Nat) → Nat → List Item → List (Nat × Nat) × Nat × List Item
  | 0, a, y, R => (a, y, R)
  | f + 1, a, y, b v :: R => norm f a (y + v) R
  | f + 1, a, y, p _ 0 :: R => norm f a y R
  | f + 1, a, y, p v (n + 1) :: R => norm f (put v n (put y 1 a)) v R
  | f + 1, a, y, R => match strip [false, true] R with
    | some R' => norm f a (y + 1) R'
    | none => match strip sS R with
      | some R' => norm f (put y 1 a) 0 R'
      | none => (a, y, R)

theorem blk_add (m n : Nat) (T : Tape) : blk (m + n) T = blk m (blk n T) := rep_add m n _ T

theorem norm_ok (T : Tape) : ∀ (f : Nat) (a : List (Nat × Nat)) (y : Nat) (R : List Item),
    sl (ex (norm f a y R).1) (blk (norm f a y R).2.1 (den (norm f a y R).2.2 T)) = sl (ex a) (blk y (den R T)) := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro a y R
    have last : ∀ R, sl (ex (match strip [false, true] R with
        | some R' => norm f a (y + 1) R'
        | none => match strip sS R with
          | some R' => norm f (put y 1 a) 0 R'
          | none => (a, y, R)).1) (blk (match strip [false, true] R with
        | some R' => norm f a (y + 1) R'
        | none => match strip sS R with
          | some R' => norm f (put y 1 a) 0 R'
          | none => (a, y, R)).2.1 (den (match strip [false, true] R with
        | some R' => norm f a (y + 1) R'
        | none => match strip sS R with
          | some R' => norm f (put y 1 a) 0 R'
          | none => (a, y, R)).2.2 T)) = sl (ex a) (blk y (den R T)) := by
      intro R
      split
      · next R' e => rw [ih, strip_ok e, blk_add]; rfl
      · split
        · next R' e => rw [ih, strip_ok e, ex_put, sl_append]; rfl
        · rfl
    match R with
    | [] => exact last []
    | c x :: R => exact last (c x :: R)
    | b v :: R => simp only [norm]; rw [ih]; simp only [den, blk_add]
    | p _ 0 :: R => simp only [norm]; rw [ih]; rfl
    | p v (n + 1) :: R =>
      simp only [norm]
      rw [ih, ex_put, ex_put, ← List.append_assoc, sl_append]
      show _ = sl (ex a) (blk y (row v (n + 1) (den R T)))
      rw [sl_enter]; rfl

/-! ## Sweeps that the last block can pay -/

/-- `c` sweeps, for every last block that can pay them. -/
def Z (k : Nat) (ds : List Nat) (y : Nat) (T : Tape) (ds' : List Nat) (y' : Nat) (T' : Tape) : Prop :=
  ∀ z, Rch (k * (k + 2 * z)) (erec (zone (z + 2 * k) ds y T)) (erec (zone z ds' y' T'))

theorem Z.refl (ds : List Nat) (y : Nat) (T : Tape) : Z 0 ds y T ds y T := fun z => by
  rw [Nat.zero_mul]; exact Rch.refl _

theorem Z.seq {i k : Nat} {ds ds1 ds2 : List Nat} {y y1 y2 : Nat} {T T1 T2 : Tape} (h : Z i ds y T ds1 y1 T1)
    (h' : Z k ds1 y1 T1 ds2 y2 T2) : Z (i + k) ds y T ds2 y2 T2 := by
  intro z
  have h1 := h (z + 2 * k)
  rw [show z + 2 * k + 2 * i = z + 2 * (i + k) by omega] at h1
  refine (h1.seq (h' z)).le ?_
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm _ 2 _, Nat.mul_comm k i]
  omega

theorem Z.one {y y' : Nat} {T T' : Tape} (ds : List Nat) (h : Trn y T (blk y' T')) : Z 1 ds y T ds y' T' := by
  obtain ⟨n, h⟩ := h
  exact fun z => ⟨_, by omega, sweep_two h z ds⟩

theorem Z.pairs (ds : List Nat) (x : Nat) (T : Tape) : ∀ k y, Z (2 * k) ds y (cons true (blk (x + 2 * k) T)) ds (y + 8 * k)
    (cons true (blk x T))
  | 0, y => Z.refl _ _ _
  | k + 1, y => by
    have h1 := Z.one ds (trn_1 y (blk (x + 2 * (k + 1)) T))
    have h2 : Z 1 ds (y + 3) (cons false (blk (x + 2 * (k + 1)) T)) ds (y + 3 + 5) (cons true (blk (x + 2 * k) T)) :=
      Z.one ds (trn_0010 (y + 3) (cons true (blk (x + 2 * k) T)))
    have h := (h1.seq h2).seq (Z.pairs ds x T k (y + 3 + 5))
    rw [show 1 + 1 + 2 * k = 2 * (k + 1) by omega, show y + 3 + 5 + 8 * k = y + 8 * (k + 1) by omega] at h
    exact h

theorem trn_edge (y : Nat) : Trn y blank (blk y (app sS (blk 2 blank))) := by
  have h := trn_000 y blank
  rw [show app [false, false, false] blank = blank by simp only [app_cons, app_nil, cons_false_blank]] at h
  exact h

theorem Z.edge1 (ds : List Nat) (y : Nat) : Z 1 ds y blank (y :: ds) 2 blank := by
  obtain ⟨n, h⟩ := trn_edge y
  exact fun z => ⟨_, by omega, sweep_two h z ds⟩

theorem Z.edge (ds : List Nat) (y : Nat) : ∀ k, Z (k + 1) ds y blank (List.replicate k 2 ++ y :: ds) 2 blank
  | 0 => Z.edge1 ds y
  | k + 1 => (Z.edge ds y k).seq (Z.edge1 _ 2)

/-! ## The rules on lists -/

/-- One turn: the new first block and the rest.  Past a `001110` the signal can meet whole blocks and separators, which
it crosses. -/
def turn : Nat → Nat → List Item → Option (Nat × List Item)
  | 0, _, _ => none
  | f + 1, y, b v :: R => turn f (y + v) R
  | f + 1, y, p v (n + 1) :: R => match turn f v R with
    | some (y', R') => some (y, mkP v n (p y' 1 :: R'))
    | none => none
  | f + 1, y, R => match strip [true] R with
    | some R' => some (y + 3, c false :: R')
    | none => match strip [false, false, false] R with
      | some R' => some (y, p 2 1 :: R')
      | none => match strip [false, false, true, false] R with
        | some R' => some (y + 5, R')
        | none => match strip [false, false, true, true, true, false] R with
          | some R' => turn f (y + 3) R'
          | none => match strip [false, true] R with
            | some R' => turn f (y + 1) R'
            | none => match strip sS R with
              | some R' => match turn f 0 R' with
                | some (y', R'') => some (y, p y' 1 :: R'')
                | none => none
              | none => none

theorem trn_row {v y' : Nat} {T T' : Tape} (h : Trn v T (blk y' T')) : ∀ n y,
    Trn y (row v (n + 1) T) (blk y (row v n (row y' 1 T')))
  | 0, _ => trn_S (trn_blk (by rw [Nat.zero_add]; exact h))
  | n + 1, _ => trn_S (trn_blk (by rw [Nat.zero_add]; exact trn_row h n v))

theorem turn_ok (T : Tape) (f : Nat) : ∀ {y : Nat} {R : List Item} {y' : Nat} {R' : List Item},
    turn f y R = some (y', R') → Trn y (den R T) (blk y' (den R' T)) := by
  induction f with
  | zero => intro _ _ _ _ h; cases h
  | succ f ih =>
    intro y R y' R' h
    unfold turn at h
    split at h
    · contradiction
    · next e => cases e; exact trn_blk (ih h)
    · next e =>
      cases e
      split at h
      · next e1 =>
        cases h
        rw [den_mkP]
        exact trn_row (ih e1) _ _
      · cases h
    · next e _ _ =>
      cases e
      split at h
      · next e1 => cases h; rw [strip_ok e1]; exact trn_1 _ _
      · split at h
        · next e1 => cases h; rw [strip_ok e1]; exact trn_000 _ _
        · split at h
          · next e1 => cases h; rw [strip_ok e1]; exact trn_0010 _ _
          · split at h
            · next e1 => rw [strip_ok e1]; exact trn_001110 (ih h)
            · split at h
              · next e1 => rw [strip_ok e1]; exact trn_blk (j := 1) (ih h)
              · split at h
                · next e1 =>
                  split at h
                  · next e2 => cases h; rw [strip_ok e1]; exact trn_S (ih e2)
                  · cases h
                · cases h

/-- The block in front. -/
def lead : List Item → Nat × List Item
  | b v :: R => let r := lead R; (v + r.1, r.2)
  | c false :: c true :: R => let r := lead R; (r.1 + 1, r.2)
  | R => (0, R)

theorem lead_ok (T : Tape) (R : List Item) : den R T = blk (lead R).1 (den (lead R).2 T) := by
  induction R using lead.induct with
  | case1 v R ih => simp only [lead, den, blk_add]; rw [← ih]
  | case2 R ih => simp only [lead, den]; rw [ih]; rfl
  | case3 R h1 h2 =>
    unfold lead
    split
    · next h => exact absurd rfl (h1 _ _)
    · next h => exact absurd rfl (h2 _)
    · rfl

def op1 (y : Nat) (R : List Item) : Option (Nat × Nat × List Item) :=
  match turn 100000 y R with
  | some (y', R') => some (1, y', R')
  | none => none

/-- One turn, or many pairs of turns inside one block, with at most `m` sweeps in the second case:
the number of sweeps, the new first block and the rest. -/
def op (m y : Nat) : List Item → Option (Nat × Nat × List Item)
  | c true :: R1 =>
    let r := lead R1
    let k := min (r.1 / 2) (m / 2)
    if k = 0 then op1 y (c true :: R1) else some (2 * k, y + 8 * k, c true :: mkB (r.1 - 2 * k) r.2)
  | R => op1 y R

theorem op1_ok {y : Nat} {R : List Item} {k y' : Nat} {R' : List Item} (h : op1 y R = some (k, y', R')) (T : Tape)
    (ds : List Nat) : Z k ds y (den R T) ds y' (den R' T) := by
  unfold op1 at h
  split at h
  · next e => cases h; exact Z.one ds (turn_ok T _ e)
  · cases h

theorem op_ok {m y : Nat} {R : List Item} {k y' : Nat} {R' : List Item} (h : op m y R = some (k, y', R')) (T : Tape)
    (ds : List Nat) : Z k ds y (den R T) ds y' (den R' T) := by
  unfold op at h
  split at h
  · next R1 =>
    simp only at h
    split at h
    · exact op1_ok h T ds
    · cases h
      have hk : min ((lead R1).1 / 2) (m / 2) ≤ (lead R1).1 / 2 := Nat.min_le_left _ _
      have hp := Z.pairs ds ((lead R1).1 - 2 * min ((lead R1).1 / 2) (m / 2)) (den (lead R1).2 T)
        (min ((lead R1).1 / 2) (m / 2)) y
      rw [Nat.sub_add_cancel (by omega), ← lead_ok] at hp
      simp only [den, den_mkB]
      exact hp
  · exact op1_ok h T ds

/-! ## Rows of equal blocks -/

/-- Runs the rules until the first block is `y0` and the rest is `it` again. -/
def cyc (m : Nat) (it : List Item) (y0 : Nat) : Nat → Nat → List (Nat × Nat) → Nat → List Item →
    Option (Nat × List (Nat × Nat))
  | 0, _, _, _, _ => none
  | f + 1, k, a, y, R => match op m y R with
    | none => none
    | some (k1, y1, R1) =>
      let r := norm 40 [] y1 R1
      let a' := join r.1 a
      if r.2.1 = y0 ∧ r.2.2 = it then some (k + k1, a') else cyc m it y0 f (k + k1) a' r.2.1 r.2.2

theorem Z.norm {k : Nat} {ds : List Nat} {y : Nat} {T : Tape} {ds' : List Nat} {y' : Nat} {R : List Item} {T' : Tape}
    (h : Z k ds y T ds' y' (den R T')) (f : Nat) :
    Z k ds y T (ex (norm f [] y' R).1 ++ ds') (norm f [] y' R).2.1 (den (norm f [] y' R).2.2 T') := by
  intro z
  have h := h z
  have e := norm_ok T' f [] y' R
  rw [show sl (ex []) (blk y' (den R T')) = blk y' (den R T') from rfl] at e
  unfold zone at h ⊢
  rw [sl_append, e]
  exact h

theorem cyc_ok {m : Nat} {it : List Item} {y0 : Nat} (T : Tape) (ds : List Nat) {y00 : Nat} {T0 : Tape} :
    ∀ {f k : Nat} {a : List (Nat × Nat)} {y : Nat} {R : List Item} {k' : Nat} {a' : List (Nat × Nat)},
    cyc m it y0 f k a y R = some (k', a') → Z k ds y00 T0 (ex a ++ ds) y (den R T) →
    Z k' ds y00 T0 (ex a' ++ ds) y0 (den it T)
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | f + 1, k, a, y, R, k', a', h, hz => by
    simp only [cyc] at h
    split at h
    · cases h
    · next k1 y1 R1 e =>
      have h1 := (hz.seq (op_ok e T _)).norm 40
      rw [← List.append_assoc, ← ex_join] at h1
      split at h
      · next hc => cases h; rw [hc.1, hc.2] at h1; exact h1
      · exact cyc_ok T ds h h1

/-- The items before the first row, the row, and the rest. -/
def spl : Nat → List Item → Option (List Item × Nat × Nat × List Item)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, p v n :: R => some ([], v, n, R)
  | f + 1, i :: R => match spl f R with
    | some (it, v, n, R') => some (i :: it, v, n, R')
    | none => none

theorem spl_ok : ∀ {f : Nat} {R it : List Item} {v n : Nat} {R' : List Item}, spl f R = some (it, v, n, R') →
    R = it ++ p v n :: R'
  | 0, _, _, _, _, _, h => by cases h
  | _ + 1, [], _, _, _, _, h => by cases h
  | f + 1, i :: R, it, v, n, R', h => by
    unfold spl at h
    split at h
    · contradiction
    · contradiction
    · next e1 e2 => cases e2; cases h; rfl
    · next e1 e2 =>
      cases e1; cases e2
      split at h
      · next e => cases h; rw [spl_ok e]; rfl
      · cases h

/-- A row met by the defect: the sweeps, the row of blocks that joins the zone, and the rest. -/
def jump (z y : Nat) (R : List Item) : Option (Nat × Nat × Nat × List Item) :=
  match spl 8 R with
  | none => none
  | some (it, v, n, R') => if n < 2 then none else
    match cyc z it y 40 0 [] y (it ++ [p v 1]) with
    | some (k, [(u, m)]) =>
      let j := min n (z / (2 * k))
      if j < 1 then none else some (j * k, u, j * m, it ++ mkP v (n - j) R')
    | _ => none

theorem Z.row {k u m y v : Nat} {it : List Item}
    (h : ∀ T ds, Z k ds y (den it (row v 1 T)) (List.replicate m u ++ ds) y (den it T)) (T : Tape) (ds : List Nat) :
    ∀ j, Z (j * k) ds y (den it (row v j T)) (List.replicate (j * m) u ++ ds) y (den it T)
  | 0 => by rw [Nat.zero_mul, Nat.zero_mul]; exact Z.refl _ _ _
  | j + 1 => by
    have h1 := h (H3006.row v j T) ds
    have h2 := (h1.seq (Z.row h T _ j))
    rw [← row_add, ← List.append_assoc, List.replicate_append_replicate] at h2
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (j * k), show j + 1 = 1 + j by omega]
    exact h2

theorem jump_ok {z y : Nat} {R : List Item} {k u m : Nat} {R' : List Item} (h : jump z y R = some (k, u, m, R'))
    (T : Tape) (ds : List Nat) : Z k ds y (den R T) (List.replicate m u ++ ds) y (den R' T) := by
  unfold jump at h
  split at h
  · cases h
  · next it v n R1 e =>
    split at h
    · cases h
    · split at h
      · next k1 u1 m1 e1 =>
        simp only at h
        split at h
        · cases h
        · cases h
          have h1 := Z.row (k := k1) (u := u) (m := m1) (y := y) (v := v) (it := it) (fun T ds => by
            have := cyc_ok T ds (T0 := den it (H3006.row v 1 T)) e1 (by rw [den_append]; exact Z.refl _ _ _)
            simpa only [ex, List.append_nil] using this)
            (H3006.row v (n - min n (z / (2 * k1))) (den R1 T)) ds (min n (z / (2 * k1)))
          rw [← row_add, Nat.add_sub_cancel' (Nat.min_le_left _ _)] at h1
          rw [spl_ok e, den_append, den_append, den_mkP]
          exact h1
      · cases h

/-! ## The run -/

/-- An E-record: a zone of one block and what is left of it, or the last block, the other blocks of the zone (rows, the
nearest to the defect first), the first block and what is left of it. -/
inductive Rec where
  | one (y : Nat) (R : List Item)
  | many (z : Nat) (ds : List (Nat × Nat)) (y : Nat) (R : List Item)
  deriving Repr

def Rec.tape : Rec → Tape
  | .one y R => blk y (den R blank)
  | .many z ds y R => zone z (ex ds) y (den R blank)

/-- Take off the last block of the zone. -/
def last : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (v, n) :: ds => match last ds with
    | some (u, ds') => some (u, (v, n) :: ds')
    | none => match n with
      | 0 => none
      | n + 1 => some (v, if n = 0 then [] else [(v, n)])

theorem last_none : ∀ {ds : List (Nat × Nat)}, last ds = none → ex ds = []
  | [], _ => rfl
  | (v, n) :: ds, h => by
    simp only [last] at h
    split at h
    · cases h
    · next e =>
      split at h
      · simp only [ex, last_none e]; rfl
      · cases h

theorem last_some : ∀ {ds : List (Nat × Nat)} {u : Nat} {ds' : List (Nat × Nat)}, last ds = some (u, ds') →
    ex ds = ex ds' ++ [u]
  | [], _, _, h => by cases h
  | (v, n) :: ds, u, ds', h => by
    simp only [last] at h
    split at h
    · next e => cases h; simp only [ex, last_some e, List.append_assoc]
    · next e =>
      split at h
      · cases h
      · next n =>
        cases h
        simp only [ex, last_none e, List.append_nil, List.replicate_succ']
        split
        · next h0 => rw [h0]; rfl
        · simp only [ex, List.append_nil]

/-- Sort a tape into a record. -/
def settle (y : Nat) (R : List Item) : Rec :=
  let r := norm 1000000 [] y R
  match last r.1 with
  | none => .one r.2.1 r.2.2
  | some (z, ds) => .many z ds r.2.1 r.2.2

theorem settle_ok (y : Nat) (R : List Item) : (settle y R).tape = blk y (den R blank) := by
  have e := norm_ok blank 1000000 [] y R
  rw [show sl (ex []) (blk y (den R blank)) = blk y (den R blank) from rfl] at e
  rw [← e]
  unfold settle
  simp only
  split
  · next h => rw [last_none h]; rfl
  · next h => rw [last_some h, sl_append]; rfl

/-- The zone put back as rows, the nearest to the head first. -/
def back : List (Nat × Nat) → List Item → List Item
  | [], X => X
  | (v, n) :: ds, X => back ds (mkP v n X)

theorem sl_same (v : Nat) (X : Tape) : ∀ n, app sS (sl (List.replicate n v) X) = row v n (app sS X)
  | 0 => rfl
  | n + 1 => by
    show app sS (sl (List.replicate n v) (blk v (app sS X))) = _
    rw [sl_same v _ n, row_add]; rfl

theorem back_ok (T X : Tape) : ∀ (ds : List (Nat × Nat)) (R : List Item), den R T = app sS X →
    den (back ds R) T = app sS (sl (ex ds) X)
  | [], R, h => h
  | (v, n) :: ds, R, h => by
    simp only [back, ex, sl_append]
    refine back_ok T _ ds _ ?_
    rw [den_mkP, h, sl_same]

theorem app_inj : ∀ {w : List Bool} {X Y : Tape}, app w X = app w Y → X = Y
  | [], _, _, h => h
  | a :: w, X, Y, h => by
    have := congrArg tail h
    simp only [app_cons, tail_cons] at this
    exact app_inj this

def zeros : List Item → Bool
  | [] => true
  | c false :: R => zeros R
  | _ => false

theorem zeros_ok : ∀ {R : List Item}, zeros R = true → den R blank = blank
  | [], _ => rfl
  | c false :: R, h => by simp only [den, zeros_ok (R := R) h, cons_false_blank]
  | c true :: _, h => by cases h
  | b _ :: _, h => by cases h
  | p _ _ :: _, h => by cases h

/-- Six blank cells beyond the left end. -/
def pad (R : List Item) : List Item := R ++ [c false, c false, c false, c false, c false, c false]

theorem pad_ok (R : List Item) : den (pad R) blank = den R blank := by
  rw [pad, den_append]
  simp only [den, cons_false_blank]

/-- One turn, with blank tape beyond the list. -/
def turnE (y : Nat) (R : List Item) : Option (Nat × List Item) :=
  match turn 100000 y R with
  | some r => some r
  | none => turn 100000 y (pad R)

theorem turnE_ok {y : Nat} {R : List Item} {y' : Nat} {R' : List Item} (h : turnE y R = some (y', R')) :
    Trn y (den R blank) (blk y' (den R' blank)) := by
  unfold turnE at h
  split at h
  · next e => cases h; exact turn_ok blank _ e
  · rw [← pad_ok]; exact turn_ok blank _ h

/-- After `k` sweeps with a last block `z`: the blocks passed join the zone, and a row of equal blocks is crossed. -/
def pay (z : Nat) (ds : List (Nat × Nat)) (k y1 : Nat) (R1 : List Item) : Option (Nat × Rec) :=
  if z < 2 * k then none else
  let r := norm 1000000 [] y1 R1
  let z1 := z - 2 * k
  let ds1 := join r.1 ds
  match r.1, jump z1 r.2.1 r.2.2 with
  | _ :: _, some (j, u, m, R2) => if z1 < 2 * j then none else
      some (k * (k + 2 * z1) + j * (j + 2 * (z1 - 2 * j)), .many (z1 - 2 * j) (put u m ds1) r.2.1 R2)
  | _, _ => some (k * (k + 2 * z1), .many z1 ds1 r.2.1 r.2.2)

/-- Sweeps with a last block of at least 2. -/
def sweeps (z : Nat) (ds : List (Nat × Nat)) (y : Nat) (R : List Item) : Option (Nat × Rec) :=
  if zeros R then
    let k := z / 2 - 1
    if z < 2 * (k + 1) then none else
    some ((k + 1) * (k + 1 + 2 * (z - 2 * (k + 1))), .many (z - 2 * (k + 1)) (put 2 k (put y 1 ds)) 2 [])
  else match op (z / 2) y R with
    | some (k, y1, R1) => pay z ds k y1 R1
    | none => match op (z / 2) y (pad R) with
      | some (k, y1, R1) => pay z ds k y1 R1
      | none => none

/-- A zone of one block 0 or 1. -/
def short (y : Nat) (R : List Item) : Option (Nat × List Item) :=
  match pop R with
  | some (true, R') => some (y + 1, c false :: R')
  | _ => none

/-- One sweep of a zone of one block `y + 2`. -/
def single1 (y : Nat) (R : List Item) : Option (Nat × Rec) :=
  match turnE y R with
  | none => none
  | some (y1, R1) => some (1, settle y1 R1)

/-- A zone of one block `y + 2`: one sweep, or many pairs inside the next block. -/
def single (y : Nat) : List Item → Option (Nat × Rec)
  | c true :: R1 =>
    let r := lead R1
    let k := r.1 / 2
    if k = 0 then single1 y (c true :: R1) else
      some (k, settle (y + 2 + 4 * k) (c true :: mkB (r.1 - 2 * k) r.2))
  | R => single1 y R

/-- From a record to a later one, with a lower bound for the steps. -/
def next : Rec → Option (Nat × Rec)
  | .many (z + 2) ds y R => sweeps (z + 2) ds y R
  | .many 1 ds y R => match turnE y R with
    | none => none
    | some (y1, R1) => match last ds with
      | none => some (1, settle (y1 + 2) R1)
      | some (v, ds0) =>
        let r := norm 1000000 [] y1 R1
        some (1, .many (v + 2) (join r.1 ds0) r.2.1 r.2.2)
  | .many 0 ds y R => match turnE y R with
    | none => none
    | some (y1, R1) => match strip sS (back ds (p y1 1 :: R1)) with
      | none => none
      | some R2 => some (1, .one 0 (c true :: c true :: c false :: R2))
  | .one (y + 2) R => single y R
  | .one y R => match short y R with
    | none => none
    | some (y1, R1) => some (1, settle y1 R1)

/-- Runs at least `N` steps. -/
def go : Nat → Nat → Rec → Bool
  | 0, _, _ => false
  | f + 1, N, s => match next s with
    | none => false
    | some (k, s') => if N ≤ k then true else go f (N - k) s'

theorem pay_ok {z k y1 : Nat} {ds : List (Nat × Nat)} {R1 : List Item} {n : Nat} {s : Rec} {y : Nat} {T : Tape}
    (h : pay z ds k y1 R1 = some (n, s)) (hz : Z k (ex ds) y T (ex ds) y1 (den R1 blank)) :
    Rch n (erec (zone z (ex ds) y T)) (erec s.tape) := by
  unfold pay at h
  split at h
  · cases h
  · next hk =>
    have h1 := hz.norm 1000000
    rw [← ex_join] at h1
    simp only at h
    split at h
    · next j u m R2 e0 e =>
      split at h
      · cases h
      · next hj =>
        cases h
        have h2 := h1 (z - 2 * k)
        have h3 := (jump_ok e blank (ex (join (norm 1000000 [] y1 R1).1 ds))) (z - 2 * k - 2 * j)
        rw [Nat.sub_add_cancel (by omega)] at h2 h3
        rw [← ex_put] at h3
        exact h2.seq h3
    · cases h
      have h2 := h1 (z - 2 * k)
      rw [Nat.sub_add_cancel (by omega)] at h2
      exact h2

theorem sweeps_ok {z : Nat} {ds : List (Nat × Nat)} {y : Nat} {R : List Item} {n : Nat} {s : Rec}
    (h : sweeps z ds y R = some (n, s)) : Rch n (erec (Rec.many z ds y R).tape) (erec s.tape) := by
  unfold sweeps at h
  simp only at h
  split at h
  · next hR =>
    split at h
    · cases h
    · next hz =>
      cases h
      have h1 := Z.edge (ex ds) y (z / 2 - 1) (z - 2 * (z / 2 - 1 + 1))
      rw [show z - 2 * (z / 2 - 1 + 1) + 2 * (z / 2 - 1 + 1) = z from Nat.sub_add_cancel (Nat.le_of_not_lt hz),
        show y :: ex ds = List.replicate 1 y ++ ex ds from rfl, ← ex_put, ← ex_put] at h1
      simp only [Rec.tape, zeros_ok hR]
      exact h1
  · split at h
    · next e => exact pay_ok h (op_ok e blank _)
    · split at h
      · next e =>
        have := pay_ok h (op_ok e blank _)
        rw [pad_ok] at this
        exact this
      · cases h

theorem one_ok {y : Nat} {T : Tape} {T' : Tape} (h : Trn y T T') : Rch 1 (erec (blk (y + 2) T)) (erec T') := by
  obtain ⟨n, h⟩ := h
  exact ⟨_, by omega, sweep_single h⟩

theorem one_pairs (x : Nat) (T : Tape) : ∀ k y, Rch k (erec (blk (y + 2) (cons true (blk (x + 2 * k) T))))
    (erec (blk (y + 2 + 4 * k) (cons true (blk x T))))
  | 0, _ => Rch.refl _
  | k + 1, y => by
    have h1 := one_ok (trn_1 y (blk (x + 2 * (k + 1)) T))
    have h2 := one_ok (trn_0010 (y + 1) (cons true (blk (x + 2 * k) T)))
    have h := (h1.seq h2).seq (one_pairs x T k (y + 4))
    rw [show y + 4 + 2 + 4 * k = y + 2 + 4 * (k + 1) by omega] at h
    exact h.le (by omega)

theorem single1_ok {y : Nat} {R : List Item} {n : Nat} {s : Rec} (h : single1 y R = some (n, s)) :
    Rch n (erec (blk (y + 2) (den R blank))) (erec s.tape) := by
  unfold single1 at h
  split at h
  · cases h
  · next e => cases h; rw [settle_ok]; exact one_ok (turnE_ok e)

theorem single_ok {y : Nat} {R : List Item} {n : Nat} {s : Rec} (h : single y R = some (n, s)) :
    Rch n (erec (blk (y + 2) (den R blank))) (erec s.tape) := by
  unfold single at h
  split at h
  · next R1 =>
    simp only at h
    split at h
    · exact single1_ok h
    · cases h
      have h1 := one_pairs ((lead R1).1 - 2 * ((lead R1).1 / 2)) (den (lead R1).2 blank) ((lead R1).1 / 2) y
      rw [Nat.sub_add_cancel (by omega), ← lead_ok] at h1
      rw [settle_ok]
      simp only [den, den_mkB]
      exact h1
  · exact single1_ok h

theorem next_ok {s : Rec} {n : Nat} {s' : Rec} (h : next s = some (n, s')) : Rch n (erec s.tape) (erec s'.tape) := by
  unfold next at h
  split at h
  · exact sweeps_ok h
  · next ds y R =>
    split at h
    · cases h
    · next y1 R1 e =>
      obtain ⟨m, ht⟩ := turnE_ok e
      have h1 : Rch 1 (erec (zone 1 (ex ds) y (den R blank))) (erec (blk 2 (sl (ex ds) (blk y1 (den R1 blank))))) :=
        ⟨_, by omega, sweep_one ht (ex ds)⟩
      split at h
      · next e2 =>
        cases h
        rw [last_none e2] at h1
        rw [settle_ok, Nat.add_comm y1 2, blk_add]
        simp only [Rec.tape, last_none e2]
        exact h1
      · next v ds0 e2 =>
        cases h
        have e3 := norm_ok blank 1000000 [] y1 R1
        rw [show sl (ex []) (blk y1 (den R1 blank)) = blk y1 (den R1 blank) from rfl] at e3
        simp only [Rec.tape, ex_join]
        rw [last_some e2, sl_append] at h1
        have e4 : zone (v + 2) (ex (norm 1000000 [] y1 R1).1 ++ ex ds0) (norm 1000000 [] y1 R1).2.1
            (den (norm 1000000 [] y1 R1).2.2 blank) = blk 2 (sl [v] (sl (ex ds0) (blk y1 (den R1 blank)))) := by
          rw [zone, sl_append, e3, Nat.add_comm v 2, blk_add]; rfl
        rw [e4, last_some e2]
        exact h1
  · next ds y R =>
    split at h
    · cases h
    · next y1 R1 e =>
      split at h
      · cases h
      · next R2 e2 =>
        cases h
        obtain ⟨m, ht⟩ := turnE_ok e
        have h1 := back_ok blank (blk y1 (den R1 blank)) ds (p y1 1 :: R1) rfl
        rw [strip_ok e2] at h1
        have h2 : Rch 1 (erec (zone 0 (ex ds) y (den R blank))) _ := ⟨_, by omega, sweep_zero ht (ex ds)⟩
        rw [← app_inj h1] at h2
        exact h2
  · exact single_ok h
  · next y R _ =>
    split at h
    · cases h
    · next y1 R1 e =>
      cases h
      unfold short at e
      split at e
      · next e1 =>
        cases e
        rw [settle_ok]
        simp only [Rec.tape]
        rw [pop_ok e1]
        exact ⟨_, by omega, record1_d1 y _⟩
      · cases e

theorem go_ok : ∀ {f N : Nat} {s : Rec}, go f N s = true → ∃ x, steps N (erec s.tape) = some x
  | 0, _, _, h => by cases h
  | f + 1, N, s, h => by
    simp only [go] at h
    split at h
    · cases h
    · next k s' e =>
      obtain ⟨n, hn, h1⟩ := next_ok e
      split at h
      · next hk =>
        rw [show n = N + (n - N) by omega] at h1
        exact steps_le trans h1
      · next hk =>
        obtain ⟨x, h2⟩ := go_ok h
        have h3 := steps_seq trans h1 h2
        rw [show n + (N - k) = N + (n - k) by omega] at h3
        exact steps_le trans h3

/-- The record of the run at step 431. -/
def start : Rec := .one 5 [c true, p 2 3]

/-- If the simulator runs `N` steps, so does the machine from blank tape. -/
theorem runs {f N : Nat} (h : go f N start = true) : ∃ x, steps N init = some x := by
  obtain ⟨x, h1⟩ := go_ok h
  have h2 := steps_seq trans reach431 h1
  rw [Nat.add_comm] at h2
  exact steps_le trans h2

end H3006
