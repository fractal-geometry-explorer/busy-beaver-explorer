import Rules

/-!
# The machine is a game on two lists of numbers

The table 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF only ever turns in one way (C on a 0 with `1 0` on its left), and
between two turns it goes right through a fixed word automaton. So a tape can be written as numbers:

* left of the head, runs of 1s separated by single 0s: `u + 1` for the nearest run, the others in the list `L`;
* right of the head, segments `(p, j)` standing for `1^p 0^j 101`, then `1^e` and blank.

`next` is one move of the game; `none` means a halt. `sim`: every move is a run of at least one machine step, and the
machine halts where the game stops. So the machine halts from such a tape iff the game stops (`halts_iff`).
-/

namespace H21851

open TM

/-- Runs of 1s, nearest first, each followed by a 0. -/
def lt : List Nat → Tape
  | [] => blank
  | r :: L => rep r [true] (cons false (lt L))

/-- Segments `1^p 0^j 101`, then `1^e` and blank. -/
def rt (e : Nat) : List (Nat × Nat) → Tape
  | [] => rep e [true] blank
  | (p, j) :: R => rep p [true] (rep j [false] (app [true, false, true] (rt e R)))

/-- A position: `b` tells whether the head stands in state B (or in A), always with a 1 on its left. -/
structure Pos where
  b : Bool
  u : Nat
  L : List Nat
  R : List (Nat × Nat)
  e : Nat
  deriving DecidableEq, Repr

/-- The tape and state of a position. -/
def Pos.cfg (g : Pos) : Config :=
  ⟨rep (g.u + 1) [true] (cons false (lt g.L)), rt g.e g.R, if g.b then .B else .A⟩

/-- A turn: the front segment `(0, m)` is new, the next run on the left gets one more 1. -/
def turn (m : Nat) (L : List Nat) (R : List (Nat × Nat)) (e : Nat) : Pos :=
  ⟨true, L.headD 0, L.tail, (0, m) :: R, e⟩

/-- One more 1 in front of the segments. -/
def mark (m : Nat) (L : List Nat) (e : Nat) : List (Nat × Nat) → Pos
  | [] => turn m L [] (e + 1)
  | (p, j) :: R => turn m L ((p + 1, j) :: R) e

/-- `n` empty runs. -/
def zeros (n : Nat) (L : List Nat) : List Nat := List.replicate n 0 ++ L

/-- One move. -/
def next : Pos → Option Pos
  -- B at the front
  | ⟨true, u, L, [], 0⟩ => some (turn (u + 1) L [] 0)
  | ⟨true, u, L, (0, 0) :: R, e⟩ => some ⟨false, u + 3, L, R, e⟩
  | ⟨true, u, L, (0, 1) :: R, e⟩ => some ⟨false, 1, (u + 2) :: L, R, e⟩
  | ⟨true, u, L, (0, 2) :: R, e⟩ => some ⟨false, 1, 0 :: (u + 2) :: L, R, e⟩
  | ⟨true, u, L, (0, m + 3) :: R, e⟩ => some (turn (u + 1) L ((0, m) :: R) e)
  -- B on a 1 (does not come up from the positions below, but is a move)
  | ⟨true, u, L, [], e + 1⟩ => some ⟨false, u + 1, L, [], e⟩
  | ⟨true, u, L, (p + 1, j) :: R, e⟩ => some ⟨false, u + 1, L, (p, j) :: R, e⟩
  -- A on an unmarked segment
  | ⟨false, u, L, [], 0⟩ => some (turn (u + 2) L [] 0)
  | ⟨false, u, L, (0, 0) :: R, e⟩ => some (mark u L e R)
  | ⟨false, u, L, (0, 1) :: R, e⟩ => some ⟨false, u + 4, L, R, e⟩
  | ⟨false, u, L, (0, 2) :: R, e⟩ => some ⟨false, 1, (u + 3) :: L, R, e⟩
  | ⟨false, u, L, (0, 3) :: R, e⟩ => some ⟨false, 1, 0 :: (u + 3) :: L, R, e⟩
  | ⟨false, u, L, (0, j + 4) :: R, e⟩ => some (turn (u + 2) L ((0, j) :: R) e)
  -- A on a segment with one mark
  | ⟨false, u, L, [], 1⟩ => some (turn u L [] 0)
  | ⟨false, u, L, (1, 0) :: R, e⟩ => some ⟨false, 1, 0 :: (u + 1) :: L, R, e⟩
  | ⟨false, u, L, (1, j + 1) :: R, e⟩ => some (turn u L ((0, j) :: R) e)
  -- A on a segment with two marks or more
  | ⟨false, u, L, [], e + 2⟩ =>
      if e % 2 = 0 then some ⟨true, 0, zeros (e + 1) ((u + 1) :: L), [], 0⟩ else none
  | ⟨false, u, L, (p + 2, 0) :: R, e⟩ =>
      if p % 2 = 0 then none else some ⟨false, 1, zeros (p + 2) ((u + 1) :: L), R, e⟩
  | ⟨false, u, L, (p + 2, j + 1) :: R, e⟩ =>
      if p % 2 = 0 then some ⟨true, 0, zeros (p + 1) ((u + 1) :: L), (0, j) :: R, e⟩ else none

/-! ## The turn -/

theorem lt_top (L : List Nat) : cons true (lt L) = rep (L.headD 0 + 1) [true] (cons false (lt L.tail)) := by
  cases L with
  | nil => simp [lt, cons_false_blank]
  | cons r L => simp [lt]

/-- F, on a 1, goes left over 1s and erases them. -/
theorem F_back (u : Nat) (X R : Tape) :
    steps (u * 1) ⟨rep u [true] X, cons true R, .F⟩ = some ⟨X, cons true (rep u [false] R), .F⟩ := by
  have c0 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [false] R), .F⟩ :=
    fun _ _ => rfl
  exact cross_l trans c0 u X R

/-- One step or more. -/
def Reach (c c' : Config) : Prop := ∃ n, steps (n + 1) c = some c'

theorem Reach.of_steps {k : Nat} {c c' : Config} (h : steps (k + 1) c = some c') : Reach c c' := ⟨k, h⟩

theorem Reach.head {k : Nat} {c c' c'' : Config} (h : steps k c = some c') (h' : Reach c' c'') : Reach c c'' := by
  obtain ⟨n, hn⟩ := h'
  have h2 : steps (k + (n + 1)) c = some c'' := steps_seq trans h hn
  exact ⟨k + n, h2⟩

theorem turn_aux (u : Nat) (X Y : Tape) :
    Reach ⟨cons false (rep (u + 1) [true] (cons false X)), cons false Y, .C⟩
      ⟨cons true X, rep u [false] (app [true, false, true] Y), .B⟩ := by
  cases u with
  | zero => exact ⟨3, rfl⟩
  | succ v =>
    have h1 : steps 3 ⟨cons false (rep (v + 1 + 1) [true] (cons false X)), cons false Y, .C⟩ =
        some ⟨rep v [true] (cons false X), cons true (app [true, false, true] Y), .F⟩ := rfl
    refine Reach.head h1 (Reach.head (F_back v _ _) ⟨1, ?_⟩)
    rfl

/-- C on a 0 with `1^(u+1) 0` on its left turns; the front becomes `0^u 101`. -/
theorem turn_reach (u : Nat) (L : List Nat) (R : List (Nat × Nat)) (e : Nat) :
    Reach ⟨cons false (rep (u + 1) [true] (cons false (lt L))), cons false (rt e R), .C⟩ (turn u L R e).cfg := by
  have h := turn_aux u (lt L) (rt e R)
  rw [lt_top] at h
  exact h

theorem mark_reach (u : Nat) (L : List Nat) (R : List (Nat × Nat)) (e : Nat) :
    Reach ⟨cons false (rep (u + 1) [true] (cons false (lt L))), cons false (cons true (rt e R)), .C⟩
      (mark u L e R).cfg := by
  cases R with
  | nil => exact turn_reach u L [] (e + 1)
  | cons x R => exact turn_reach u L ((x.1 + 1, x.2) :: R) e

/-- A and C erase 1s in pairs. -/
theorem A_pairs (n : Nat) (L R : Tape) :
    steps (n * 2) ⟨L, rep (2 * n) [true] R, .A⟩ = some ⟨rep (2 * n) [false] L, R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [false, false] L), R, .A⟩ :=
    fun _ _ => rfl
  have e : ∀ (b : Bool) (n : Nat) (S : Tape), rep (2 * n) [b] S = rep n [b, b] S := by
    intro b n S
    induction n with
    | zero => rfl
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, rep_succ, rep_succ, ih]; rfl
  rw [e, e]
  exact cross_r trans c0 n L R

theorem lt_zeros (n : Nat) (L : List Nat) : lt (zeros n L) = rep n [false] (lt L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros, List.replicate_succ, List.cons_append, rep_succ] at *; simp [lt, ih]

theorem blank_false : cons false blank = blank := cons_false_blank

theorem turn_end (u : Nat) (L : List Nat) :
    Reach ⟨cons false (rep (u + 1) [true] (cons false (lt L))), blank, .C⟩ (turn u L [] 0).cfg := by
  have h := turn_reach u L [] 0
  rw [show rt 0 [] = blank from rfl, cons_false_blank] at h
  exact h

/-- Every move of the game is a run of one machine step or more. -/
theorem sim (g g' : Pos) (h : next g = some g') : Reach g.cfg g'.cfg := by
  unfold next at h
  split at h
  case h_1 u L => cases h; exact Reach.head (k := 4) rfl (turn_end (u + 1) L)
  case h_2 u L R e => cases h; exact ⟨2, rfl⟩
  case h_3 u L R e => cases h; exact ⟨3, rfl⟩
  case h_4 u L R e => cases h; exact ⟨6, rfl⟩
  case h_5 u L m R e => cases h; exact Reach.head (k := 4) rfl (turn_reach (u + 1) L ((0, m) :: R) e)
  case h_6 u L e => cases h; exact ⟨0, rfl⟩
  case h_7 u L p j R e => cases h; exact ⟨0, rfl⟩
  case h_8 u L => cases h; exact Reach.head (k := 5) rfl (turn_end (u + 2) L)
  case h_9 u L R e => cases h; exact Reach.head (k := 1) rfl (mark_reach u L R e)
  case h_10 u L R e => cases h; exact ⟨3, rfl⟩
  case h_11 u L R e => cases h; exact ⟨4, rfl⟩
  case h_12 u L R e => cases h; exact ⟨7, rfl⟩
  case h_13 u L j R e => cases h; exact Reach.head (k := 5) rfl (turn_reach (u + 2) L ((0, j) :: R) e)
  case h_14 u L => cases h; exact Reach.head (k := 1) rfl (turn_end u L)
  case h_15 u L R e => cases h; exact ⟨3, rfl⟩
  case h_16 u L j R e => cases h; exact Reach.head (k := 1) rfl (turn_reach u L ((0, j) :: R) e)
  case h_17 u L e =>
    split at h
    · cases h
      obtain ⟨n, rfl⟩ : ∃ n, e = 2 * n := ⟨e / 2, by omega⟩
      have h1 := A_pairs (n + 1) (rep (u + 1) [true] (cons false (lt L))) blank
      refine Reach.head h1 ⟨0, ?_⟩
      simp only [Pos.cfg, lt_zeros]
      rfl
    · cases h
  case h_18 u L p R e =>
    split at h
    · cases h
    · cases h
      obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 1 := ⟨p / 2, by omega⟩
      have h1 := A_pairs (n + 2) (rep (u + 1) [true] (cons false (lt L))) (app [false, true] (rt e R))
      have h0 : rep (2 * n + 1 + 2) [true] (app [true, false, true] (rt e R)) =
          rep (2 * (n + 2)) [true] (app [false, true] (rt e R)) := by
        rw [show 2 * (n + 2) = (2 * n + 1 + 2) + 1 from by omega]
        exact rep_app_comm (2 * n + 1 + 2) [true] (app [false, true] (rt e R))
      simp only [Pos.cfg, rt, rep_zero, h0]
      refine Reach.head h1 ⟨1, ?_⟩
      simp only [lt_zeros, show 2 * (n + 2) = (2 * n + 1 + 2) + 1 from by omega]
      rfl
  case h_19 u L p j R e =>
    split at h
    · cases h
      obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n := ⟨p / 2, by omega⟩
      have h1 := A_pairs (n + 1) (rep (u + 1) [true] (cons false (lt L)))
        (rep (j + 1) [false] (app [true, false, true] (rt e R)))
      refine Reach.head h1 ⟨0, ?_⟩
      simp only [Pos.cfg, lt_zeros]
      rfl
    · cases h

/-- C on a 0 with two 0s on its left halts. -/
theorem C_halts (X Y : Tape) : Halts trans ⟨cons false (cons false X), cons false Y, .C⟩ := ⟨2, _, rfl, rfl⟩

theorem Halts.head {k : Nat} {c c' : Config} (h : steps k c = some c') (h' : Halts trans c') : Halts trans c := by
  obtain ⟨n, d, h1, h2⟩ := h'
  exact ⟨k + n, d, steps_seq trans h h1, h2⟩

/-- Where the game stops the machine halts. -/
theorem stop (g : Pos) (h : next g = none) : Halts trans g.cfg := by
  unfold next at h
  split at h <;> try (cases h; done)
  case h_17 u L e =>
    split at h
    · cases h
    · obtain ⟨n, rfl⟩ : ∃ n, e = 2 * n + 1 := ⟨e / 2, by omega⟩
      have h1 := A_pairs (n + 1) (rep (u + 1) [true] (cons false (lt L))) (cons true blank)
      have h0 : rep (2 * n + 1 + 2) [true] blank = rep (2 * (n + 1)) [true] (cons true blank) := by
        rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 from by omega, ← rep_app_comm]; rfl
      simp only [Pos.cfg, rt, h0]
      refine Halts.head h1 (Halts.head (k := 1) rfl ?_)
      have := C_halts (rep (2 * n + 1) [false] (rep (u + 1) [true] (cons false (lt L)))) blank
      rw [cons_false_blank] at this
      exact this
  case h_18 u L p R e =>
    split at h
    · obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n := ⟨p / 2, by omega⟩
      have h1 := A_pairs (n + 1) (rep (u + 1) [true] (cons false (lt L))) (app [true, false, true] (rt e R))
      exact Halts.head h1 (Halts.head (k := 1) rfl (C_halts _ _))
    · cases h
  case h_19 u L p j R e =>
    split at h
    · cases h
    · obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 1 := ⟨p / 2, by omega⟩
      have h1 := A_pairs (n + 1) (rep (u + 1) [true] (cons false (lt L)))
        (cons true (rep (j + 1) [false] (app [true, false, true] (rt e R))))
      have h0 : ∀ Z, rep (2 * n + 1 + 2) [true] Z = rep (2 * (n + 1)) [true] (cons true Z) := by
        intro Z; rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 from by omega, ← rep_app_comm]; rfl
      simp only [Pos.cfg, rt, h0]
      exact Halts.head h1 (Halts.head (k := 1) rfl (C_halts _ _))

/-! ## The machine halts iff the game stops -/

/-- `n` moves; `none` if the game stops before. -/
def moves : Nat → Pos → Option Pos
  | 0, g => some g
  | n + 1, g => (next g).bind (moves n)

/-- The game stops. -/
def Stops (g : Pos) : Prop := ∃ n, moves n g = none

theorem moves_reach (n : Nat) : ∀ g g', moves n g = some g' → ∃ m, n ≤ m ∧ steps m g.cfg = some g'.cfg := by
  induction n with
  | zero => intro g g' h; cases h; exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    intro g g' h
    cases h1 : next g with
    | none => simp [moves, h1] at h
    | some g1 =>
      simp [moves, h1] at h
      obtain ⟨m, hm, h2⟩ := ih g1 g' h
      obtain ⟨k, h3⟩ := sim g g1 h1
      exact ⟨k + 1 + m, by omega, steps_seq trans h3 h2⟩

theorem stops_halts (n : Nat) : ∀ g, moves n g = none → Halts trans g.cfg := by
  induction n with
  | zero => intro g h; cases h
  | succ n ih =>
    intro g h
    cases h1 : next g with
    | none => exact stop g h1
    | some g1 =>
      simp [moves, h1] at h
      obtain ⟨k, h3⟩ := sim g g1 h1
      exact Halts.head h3 (ih g1 h)

/-- From every position the machine halts iff the game stops. -/
theorem halts_iff (g : Pos) : Halts trans g.cfg ↔ Stops g := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hs
    refine not_halts_of_forall trans ?_ h
    intro n
    cases h1 : moves n g with
    | none => exact absurd ⟨n, h1⟩ hs
    | some g' =>
      obtain ⟨m, hm, h2⟩ := moves_reach n g g' h1
      have e : m = n + (m - n) := by omega
      rw [e] at h2
      exact steps_le trans h2
  · rintro ⟨n, h⟩
    exact stops_halts n g h

/-- The position reached from blank tape after 10 steps: one 1 on the left, `0 101` on the right. -/
def start : Pos := ⟨true, 0, [], [(0, 1)], 0⟩

theorem Halts.after (k : Nat) : ∀ {c c' : Config}, steps k c = some c' → Halts trans c → Halts trans c' := by
  induction k with
  | zero => intro c c' h h'; cases h; exact h'
  | succ k ih =>
    intro c c' h h'
    obtain ⟨n, d, h1, h2⟩ := h'
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at h
    | some c1 =>
      simp only [TM.steps, hs] at h
      cases n with
      | zero => cases h1; rw [hs] at h2; cases h2
      | succ n => simp only [TM.steps, hs] at h1; exact ih h ⟨n, d, h1, h2⟩

theorem start_reached : steps 10 init = some start.cfg := by
  have h : steps 10 init = some ⟨fun n => (steps 10 init).elim false (fun c => c.l n),
      fun n => (steps 10 init).elim false (fun c => c.r n), .B⟩ := rfl
  rw [h]
  congr 1
  simp only [Pos.cfg, start]
  congr 1
  · funext n
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 5 => rfl

/-- **This machine halts from blank tape iff the game stops from `start`.** -/
theorem blank_halts_iff : HaltsFromBlank ↔ Stops start := by
  rw [← halts_iff]
  exact ⟨Halts.after 10 start_reached, Halts.head start_reached⟩

/-! ## A tape made of the words 00 and 101 that halts -/

/-- The segments of a row of words, `true` for 101 and `false` for 00, after `j` zeros. -/
def segs : Nat → List Bool → List (Nat × Nat)
  | _, [] => []
  | j, false :: w => segs (j + 2) w
  | j, true :: w => (0, j) :: segs 0 w

/-- Keep only the outcome, so that the kernel or the compiler can run long games. -/
def stopsWithin : Nat → Pos → Bool
  | 0, _ => false
  | n + 1, g => match next g with
    | none => true
    | some g' => stopsWithin n g'

theorem stops_of_within (n : Nat) : ∀ g, stopsWithin n g = true → Stops g := by
  induction n with
  | zero => intro g h; cases h
  | succ n ih =>
    intro g h
    cases h1 : next g with
    | none => exact ⟨1, by simp [moves, h1]⟩
    | some g1 =>
      simp only [stopsWithin, h1] at h
      obtain ⟨m, hm⟩ := ih g1 h
      exact ⟨m + 1, by simp [moves, h1, hm]⟩

/-- The cells of a row of words. -/
def cells : List Bool → List Bool
  | [] => []
  | false :: w => false :: false :: cells w
  | true :: w => true :: false :: true :: cells w

theorem rt_segs (w : List Bool) : ∀ j, rt 0 (segs j w) = rep j [false] (app (cells w) blank) := by
  induction w with
  | nil =>
    intro j
    show blank = rep j [false] blank
    induction j with
    | zero => rfl
    | succ j ih => rw [rep_succ, ← ih]; exact cons_false_blank.symm
  | cons b w ih =>
    intro j
    cases b with
    | false =>
      rw [segs, ih (j + 2)]
      show rep (j + 1 + 1) [false] _ = rep j [false] (app [false] (app [false] (app (cells w) blank)))
      rw [rep_app_comm, rep_app_comm]
    | true => simp only [segs, rt, rep_zero, ih 0]; rfl

/-- Blank on the left, the head in state F on a 0, then a 0 and the row of words. -/
def rowCfg (w : List Bool) : Config := ⟨blank, app [false, false] (app (cells w) blank), .F⟩

/-- The position after the first step. -/
def rowPos (w : List Bool) : Pos := ⟨true, 0, [], segs 1 w, 0⟩

theorem row_start (w : List Bool) : steps 1 (rowCfg w) = some (rowPos w).cfg := by
  have h : steps 1 (rowCfg w) = some ⟨cons true blank, cons false (app (cells w) blank), .B⟩ := rfl
  rw [h, ← cons_false_blank]
  simp only [Pos.cfg, rowPos, rt_segs]
  simp [lt, cons_false_blank]

/-- A row halts iff the game stops. -/
theorem row_halts_iff (w : List Bool) : Halts trans (rowCfg w) ↔ Stops (rowPos w) := by
  rw [← halts_iff]
  exact ⟨Halts.after 1 (row_start w), Halts.head (row_start w)⟩

/-- `TTT.TT.TT.T.TT.TT.TTT.TT.TT` with T = 101 and . = 00. -/
def row27 : List Bool :=
  [true, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false,
   true, true, true, false, true, true, false, true, true]

set_option maxRecDepth 100000 in
/-- **A tape made only of the words 00 and 101 can halt.** (The machine needs 146,393 steps, the game 18,665 moves before it stops.) -/
theorem row27_halts : Halts trans (rowCfg row27) :=
  (row_halts_iff row27).2 (stops_of_within 18666 _ (by decide +kernel))

/-- The same table started in state B on blank tape, which is the holdout
`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` up to the names of the states. -/
def startB : Pos := ⟨true, 0, [], [(0, 0)], 0⟩

theorem startB_reached : steps 8 (TM.blankCfg .B) = some startB.cfg := by
  have h : steps 8 (TM.blankCfg .B) = some ⟨fun n => (steps 8 (TM.blankCfg .B)).elim false (fun c => c.l n),
      fun n => (steps 8 (TM.blankCfg .B)).elim false (fun c => c.r n), .B⟩ := rfl
  rw [h]
  congr 1
  simp only [Pos.cfg, startB]
  congr 1
  · funext n
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 5 => rfl

theorem blankB_halts_iff : Halts trans (TM.blankCfg .B) ↔ Stops startB := by
  rw [← halts_iff]
  exact ⟨Halts.after 8 startB_reached, Halts.head startB_reached⟩

end H21851
