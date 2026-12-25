import Rules
import TM.Hybrid

/-!
# 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA: one excursion as a map on digit words

At the start of an excursion (B on the blank right of the tape) the tape is `1^a 0 1^(2d1+1) 0 ... 0 1^(2dn+1) 0 1 1`:
a leftmost block of length `a`, then odd blocks, written as the digits `d1 ... dn`.  `next` is the word one excursion
later.  Digits are kept nearest the right end first (`r`).  The pass goes left to the rightmost digit 0 and

* `X 0 | Y` becomes `X-1 0 | G Y` for `X >= 1`, and `P 0 0 | Y` becomes `P+1 | G Y`;
* `G` reads `Y` from the left with an open digit `c = 1`: a digit 1 adds 2 to `c`, a digit `b >= 2` writes `c`, then
  `b - 2` zeros, and opens a new digit 2.

`next_run` is the statement for every word, `iter_run` for any number of excursions, `halts_of_next`: the machine halts
at a word without a digit 0 whose leftmost block has length 1.
-/

namespace H157503

open TM

/-- `n` ones. -/
abbrev ones (n : Nat) (X : Tape) : Tape := rep n [true] X

theorem ones_two (n : Nat) (X : Tape) : rep n [true, true] X = ones (2 * n) X := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons true (rep n [true, true] X)) = _; rw [ih]; rfl

theorem ones_cons (n : Nat) (X : Tape) : ones n (cons true X) = cons true (ones n X) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (ones n (cons true X)) = _; rw [ih]; rfl

theorem ones_two' (n : Nat) (X : Tape) : rep n [true] (cons true (cons true X)) = ones (n + 2) X := by
  show ones n (cons true (cons true X)) = _
  rw [ones_cons, ones_cons]; rfl

/-- Reachable. -/
def Rch (a b : Config) : Prop := ∃ n, steps n a = some b

theorem Rch.refl (a : Config) : Rch a a := ⟨0, rfl⟩

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; exact ⟨n + m, steps_seq H157503.trans h h'⟩

/-- The tape left of a separator: digits nearest first, then the leftmost block. -/
def encL (a : Nat) : List Nat → Tape
  | [] => ones a blank
  | b :: r => ones (2 * b + 1) (cons false (encL a r))

/-- The tape right of a separator: digits left to right, then `1 1`. -/
def encR : List Nat → Tape
  | [] => ones 2 blank
  | b :: y => ones (2 * b + 1) (cons false (encR y))

/-- The configuration of a word. -/
def cfg (a : Nat) (r : List Nat) : Config := ⟨ones 2 (cons false (encL a r)), blank, .B⟩

/-! ## The sweep to the right -/

/-- `G`: `c` is the open digit, `r` the finished ones, nearest first. -/
def G (c : Nat) (r : List Nat) : List Nat → List Nat
  | [] => c :: r
  | 0 :: _ => c :: r
  | 1 :: y => G (c + 2) r y
  | (b + 2) :: y => G 2 (List.replicate b 0 ++ c :: r) y

/-- No digit 0. -/
def NZ (y : List Nat) : Prop := ∀ b ∈ y, b ≠ 0

theorem NZ.tail {b : Nat} {y : List Nat} (h : NZ (b :: y)) : NZ y := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem encL_zeros (a n : Nat) (r : List Nat) :
    encL a (List.replicate n 0 ++ r) = rep n [true, false] (encL a r) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons false (encL a (List.replicate n 0 ++ r))) = _; rw [ih]; rfl

/-- A block `1 1 1` is taken into the open block. -/
theorem three (L X : Tape) : Rch ⟨L, ones 3 (cons false X), .A⟩ ⟨ones 4 L, X, .A⟩ := ⟨10, rfl⟩

/-- The end of the sweep. -/
theorem last (L : Tape) : Rch ⟨L, ones 2 blank, .A⟩ ⟨ones 2 (cons false L), blank, .B⟩ := ⟨3, rfl⟩

/-- A block of length `2b + 5` leaves `b + 1` single 1s and opens a block of four more. -/
theorem big (b : Nat) (L X : Tape) :
    Rch ⟨L, ones (2 * (b + 2) + 1) (cons false X), .A⟩ ⟨ones 5 (cons false (rep b [true, false] L)), X, .A⟩ := by
  have h := sweep_d (b + 1) L (ones 3 (cons false X))
  rw [ones_two] at h
  have e : ones (2 * (b + 1)) (ones 3 (cons false X)) = ones (2 * (b + 2) + 1) (cons false X) := by
    rw [show 2 * (b + 2) + 1 = 2 * (b + 1) + 3 by omega]; exact (rep_add _ _ _ _).symm
  rw [e] at h
  exact Rch.trans ⟨_, h⟩ (three _ _)

theorem sweep (a : Nat) (y : List Nat) (h : NZ y) (c : Nat) (r : List Nat) :
    Rch ⟨encL a (c :: r), encR y, .A⟩ (cfg a (G c r y)) := by
  induction y generalizing c r with
  | nil => exact last _
  | cons b y ih =>
    match b, h with
    | 0, h => exact absurd rfl (h 0 (List.mem_cons_self ..))
    | 1, h =>
      refine Rch.trans (three _ _) ?_
      have := ih h.tail (c + 2) r
      rw [show encL a ((c + 2) :: r) = ones 4 (encL a (c :: r)) from by
        show ones (2 * (c + 2) + 1) _ = ones 4 (ones (2 * c + 1) _)
        rw [show 2 * (c + 2) + 1 = 4 + (2 * c + 1) by omega]; exact rep_add _ _ _ _] at this
      exact this
    | b + 2, h =>
      refine Rch.trans (big b _ _) ?_
      have := ih h.tail 2 (List.replicate b 0 ++ c :: r)
      rw [show encL a (2 :: (List.replicate b 0 ++ c :: r)) =
        ones 5 (cons false (encL a (List.replicate b 0 ++ c :: r))) from rfl, encL_zeros] at this
      exact this

/-! ## The pass to the left -/

theorem shift (k : Nat) (L X : Tape) :
    Rch ⟨ones (k + 2) (cons false L), cons false X, .D⟩ ⟨L, cons false (cons false (ones (k + 2) X)), .D⟩ := by
  have h0 : steps 2 ⟨ones (k + 2) (cons false L), cons false X, .D⟩ =
    some ⟨ones k (cons false L), cons true (cons true (cons true X)), .C⟩ := rfl
  have h := c_run k L (cons true (cons true X))
  exact ⟨_, steps_seq H157503.trans h0 (h.trans (by rw [ones_two']))⟩

theorem pass (a : Nat) (y : List Nat) (h : NZ y) (r z : List Nat) :
    Rch ⟨encL a (y ++ r), cons false (cons false (encR z)), .D⟩
      ⟨encL a r, cons false (cons false (encR (y.reverse ++ z))), .D⟩ := by
  induction y generalizing z with
  | nil => exact Rch.refl _
  | cons b y ih =>
    match b, h with
    | 0, h => exact absurd rfl (h 0 (List.mem_cons_self ..))
    | b + 1, h =>
      have := ih h.tail ((b + 1) :: z)
      rw [List.reverse_cons, List.append_assoc]
      exact Rch.trans (shift (2 * b + 1) _ _) this

/-- The turn at the right end. -/
theorem first (L : Tape) :
    Rch ⟨ones 2 (cons false L), blank, .B⟩ ⟨L, cons false (cons false (encR [])), .D⟩ := ⟨5, rfl⟩

/-! ## The word one excursion later -/

/-- The pass stops at a digit 0; `r` is the word left of it, `y` the digits right of it, left to right. -/
def turn (a : Nat) (y : List Nat) : List Nat → Option (Nat × List Nat)
  | (p + 1) :: r => some (a, G 1 (0 :: p :: r) y)
  | 0 :: b :: r => some (a, G 1 ((b + 1) :: r) y)
  | [0] => some (a + 2, G 1 [] y)
  | [] => match a with
    | 0 => none
    | 1 => some (2, G 1 [] y)
    | 2 => some (1, G 1 [] y)
    | a + 3 => some (a + 1, G 1 [0] y)

/-- The sweep while the leftmost block is still open. -/
def GL (n : Nat) : List Nat → Nat × List Nat
  | [] => (n, [])
  | 0 :: _ => (n, [])
  | 1 :: y => GL (n + 4) y
  | (b + 2) :: y => (n, G 2 (List.replicate b 0) y)

/-- The word after a left record with an even leftmost block: `b` becomes `1` and `b - 1` zeros, the last 2 becomes
`2 1 0`.  `none` if the last digit is not 2. -/
def E (r : List Nat) : List Nat → Option (List Nat)
  | [2] => some (0 :: 1 :: 2 :: r)
  | (b + 1) :: y => E (List.replicate b 0 ++ 1 :: r) y
  | _ => none

/-- A word without a digit 0: the pass reaches the leftmost block. -/
def edge (a : Nat) (y : List Nat) : Option (Nat × List Nat) :=
  if a < 2 then none
  else if a = 3 then some (GL 8 y)
  else if a % 2 = 1 then some (4, G 2 (List.replicate ((a - 5) / 2) 0) y)
  else (E (List.replicate (a / 2 - 1) 0) y).map (fun r => (4, r))

/-- The pass, digit by digit from the right end. -/
def pas (a : Nat) (y : List Nat) : List Nat → Option (Nat × List Nat)
  | [] => edge a y
  | 0 :: r => turn a y r
  | (b + 1) :: r => pas a ((b + 1) :: y) r

/-- The next word. -/
def next (w : Nat × List Nat) : Option (Nat × List Nat) := pas w.1 [] w.2

/-- The configuration of a word. -/
abbrev conf (w : Nat × List Nat) : Config := cfg w.1 w.2

/-- D on the separator right of the word `r`, with the digits `y` passed. -/
abbrev dcfg (a : Nat) (r y : List Nat) : Config := ⟨encL a r, cons false (cons false (encR y)), .D⟩

theorem stop_dec (L X : Tape) :
    Rch ⟨cons true (cons false (ones 3 L)), cons false (cons false X), .D⟩
      ⟨ones 3 (cons false (cons true (cons false (cons true L)))), X, .A⟩ := ⟨16, rfl⟩

theorem stop_inc (L X : Tape) :
    Rch ⟨cons true (cons false (cons true (cons false L))), cons false (cons false X), .D⟩
      ⟨ones 3 (cons false (ones 2 L)), X, .A⟩ := ⟨16, rfl⟩

theorem turn_run (a : Nat) (y : List Nat) (h : NZ y) (r : List Nat) (w : Nat × List Nat) (e : turn a y r = some w) :
    Rch (dcfg a (0 :: r) y) (conf w) := by
  match r, e with
  | (p + 1) :: r, e =>
    cases e
    exact Rch.trans (stop_dec (ones (2 * p) (cons false (encL a r))) _) (sweep a y h 1 (0 :: p :: r))
  | 0 :: b :: r, e =>
    cases e
    exact Rch.trans (stop_inc (encL a (b :: r)) _) (sweep a y h 1 ((b + 1) :: r))
  | [0], e =>
    cases e
    exact Rch.trans (stop_inc (ones a blank) _) (sweep (a + 2) y h 1 [])
  | [], e =>
    match a, e with
    | 1, e =>
      cases e
      have := stop_inc blank (encR y); rw [cons_false_blank] at this
      exact Rch.trans this (sweep 2 y h 1 [])
    | 2, e =>
      cases e
      have h1 : Rch ⟨cons true (cons false (ones 2 blank)), cons false (cons false (encR y)), .D⟩
        ⟨ones 3 (cons false (cons true (cons false blank))), encR y, .A⟩ := ⟨16, rfl⟩
      rw [cons_false_blank] at h1
      exact Rch.trans h1 (sweep 1 y h 1 [])
    | a + 3, e =>
      cases e
      exact Rch.trans (stop_dec (ones a blank) _) (sweep (a + 1) y h 1 [0])

/-! ## Left records -/

theorem GL_run (y : List Nat) (h : NZ y) (n : Nat) :
    Rch ⟨ones n blank, encR y, .A⟩ (conf (GL n y)) := by
  induction y generalizing n with
  | nil => exact last _
  | cons b y ih =>
    match b, h with
    | 0, h => exact absurd rfl (h 0 (List.mem_cons_self ..))
    | 1, h =>
      have := ih h.tail (n + 4)
      rw [show ones (n + 4) blank = ones 4 (ones n blank) from by rw [Nat.add_comm]; exact rep_add _ _ _ _] at this
      exact Rch.trans (three _ _) this
    | b + 2, h =>
      have := sweep n y h.tail 2 (List.replicate b 0)
      rw [show encL n (2 :: List.replicate b 0) = ones 5 (cons false (rep b [true, false] (ones n blank))) from by
        have := encL_zeros n b []; rw [List.append_nil] at this
        show ones 5 (cons false (encL n (List.replicate b 0))) = _; rw [this]; rfl] at this
      exact Rch.trans (big b _ _) this

theorem record (k : Nat) (X : Tape) :
    Rch ⟨ones (k + 2) blank, cons false X, .D⟩ ⟨ones 4 blank, ones (k + 2) X, .A⟩ := by
  have h0 : steps 2 ⟨ones (k + 2) blank, cons false X, .D⟩ = some ⟨ones k blank, cons true (cons true (cons true X)), .C⟩ := rfl
  have h := c_lead k (cons true (cons true X))
  exact ⟨_, steps_seq H157503.trans h0 (h.trans (by rw [ones_two']; rfl))⟩

theorem E_end (L : Tape) :
    Rch ⟨ones 3 (cons false L), ones 4 (cons false (ones 2 blank)), .A⟩
      ⟨ones 2 (cons false (ones 1 (cons false (ones 3 (cons false (ones 5 (cons false L))))))), blank, .B⟩ := ⟨47, rfl⟩

/-- One step of `E`: the block `2b + 1`, its first 1 already used. -/
theorem E_step (b : Nat) (L X : Tape) :
    Rch ⟨L, ones (2 * b) (cons false (cons true X)), .A⟩ ⟨ones 2 (rep b [true, false] L), X, .A⟩ := by
  have h := sweep_d b L (cons false (cons true X))
  rw [ones_two] at h
  exact ⟨_, steps_seq H157503.trans h (rfl : steps 2 _ = _)⟩

theorem E_run (y : List Nat) (r w : List Nat) (e : E r y = some w) :
    ∃ b y', y = b :: y' ∧ Rch ⟨encL 4 (1 :: r), ones (2 * b) (cons false (encR y')), .A⟩ (cfg 4 w) := by
  induction y generalizing r with
  | nil => simp [E] at e
  | cons b y ih =>
    refine ⟨b, y, rfl, ?_⟩
    by_cases h2 : b = 2 ∧ y = []
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [E, Option.some.injEq] at e
      subst e
      exact E_end _
    · match b, h2 with
      | 0, _ => simp [E] at e
      | b + 1, h2 =>
        rw [E] at e
        · obtain ⟨b', y', rfl, h⟩ := ih _ e
          refine Rch.trans (E_step (b + 1) _ (ones (2 * b') (cons false (encR y')))) ?_
          rw [show encL 4 (1 :: (List.replicate b 0 ++ 1 :: r)) =
            ones 3 (cons false (rep b [true, false] (encL 4 (1 :: r)))) from by rw [← encL_zeros]; rfl] at h
          exact h
        · intro hy hb; exact h2 ⟨by omega, by simpa using hy⟩

theorem edge_run (a : Nat) (y : List Nat) (h : NZ y) (w : Nat × List Nat) (e : edge a y = some w) :
    Rch (dcfg a [] y) (conf w) := by
  unfold edge at e
  split at e
  · cases e
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  refine Rch.trans (record k (cons false (encR y))) ?_
  split at e
  · rename_i h3
    obtain rfl : k = 1 := by omega
    cases e
    exact Rch.trans (three _ _) (GL_run y h 8)
  split at e
  · obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b + 3 := ⟨(k - 3) / 2, by omega⟩
    cases e
    rw [show (2 * b + 3 + 2 - 5) / 2 = b by omega]
    have h1 := sweep 4 y h 2 (List.replicate b 0)
    rw [show encL 4 (2 :: List.replicate b 0) = ones 5 (cons false (rep b [true, false] (ones 4 blank))) from by
        have := encL_zeros 4 b []; rw [List.append_nil] at this
        show ones 5 (cons false (encL 4 (List.replicate b 0))) = _; rw [this]; rfl] at h1
    exact Rch.trans (big b _ _) h1
  · obtain ⟨b, rfl⟩ : ∃ b, k = 2 * b := ⟨k / 2, by omega⟩
    rw [show (2 * b + 2) / 2 - 1 = b by omega] at e
    match he : E (List.replicate b 0) y with
    | none => rw [he] at e; cases e
    | some r =>
      rw [he] at e; cases e
      obtain ⟨b', y', rfl, h1⟩ := E_run y _ _ he
      refine Rch.trans (E_step (b + 1) (ones 4 blank) (ones (2 * b') (cons false (encR y')))) ?_
      rw [show encL 4 (1 :: List.replicate b 0) = ones 3 (cons false (rep b [true, false] (ones 4 blank))) from by
        have := encL_zeros 4 b []; rw [List.append_nil] at this
        show ones 3 (cons false (encL 4 (List.replicate b 0))) = _; rw [this]; rfl] at h1
      exact h1

/-! ## One excursion -/

theorem pas_run (a : Nat) (r y : List Nat) (h : NZ y) (w : Nat × List Nat) (e : pas a y r = some w) :
    Rch (dcfg a r y) (conf w) := by
  induction r generalizing y with
  | nil => exact edge_run a y h w e
  | cons b r ih =>
    match b, e with
    | 0, e => exact turn_run a y h r w e
    | b + 1, e =>
      refine Rch.trans (shift (2 * b + 1) _ _) (ih ((b + 1) :: y) ?_ e)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h x hx

/-- The statement for every word. -/
theorem next_run (w w' : Nat × List Nat) (e : next w = some w') : Rch (conf w) (conf w') :=
  Rch.trans (first _) (pas_run w.1 w.2 [] (fun _ h => absurd h (by simp)) w' e)

/-- `n` excursions. -/
def iter : Nat → Nat × List Nat → Option (Nat × List Nat)
  | 0, w => some w
  | n + 1, w => (next w).bind (iter n)

theorem iter_run (n : Nat) (w w' : Nat × List Nat) (e : iter n w = some w') : Rch (conf w) (conf w') := by
  induction n generalizing w with
  | zero => cases e; exact Rch.refl _
  | succ n ih =>
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    exact Rch.trans (next_run w v h1) (ih v h2)

theorem Rch.halts {a b : Config} (h : Rch a b) (hb : TM.Halts H157503.trans b) : TM.Halts H157503.trans a := by
  obtain ⟨n, h⟩ := h; exact TM.Hybrid.halts_back h hb

/-! ## Where it halts -/

/-- The pass over a word without a digit 0. -/
theorem pass_all (a : Nat) (r y : List Nat) (h : NZ r) : ∃ z, Rch (dcfg a r y) (dcfg a [] z) := by
  induction r generalizing y with
  | nil => exact ⟨y, Rch.refl _⟩
  | cons b r ih =>
    match b, h with
    | 0, h => exact absurd rfl (h 0 (List.mem_cons_self ..))
    | b + 1, h =>
      obtain ⟨z, hz⟩ := ih ((b + 1) :: y) h.tail
      exact ⟨z, Rch.trans (shift (2 * b + 1) _ _) hz⟩

/-- A word without a digit 0 and with a leftmost block of length 1 halts within the excursion. -/
theorem halts_word (r : List Nat) (h : NZ r) : TM.Halts H157503.trans (conf (1, r)) := by
  obtain ⟨z, hz⟩ := pass_all 1 r [] h
  refine Rch.halts (Rch.trans (first _) hz) ?_
  exact ⟨3, ⟨blank, cons false (cons false (cons true (cons true (cons false (encR z))))), .F⟩, rfl, rfl⟩

/-! ## The run from blank tape -/

/-- The word at step 29,520, nearest the right end first: `0001111 (001)^2 (01)^24 0210`. -/
def w0 : List Nat :=
  [0, 1, 2, 0] ++ (List.replicate 24 [1, 0]).flatten ++ [1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]

/-- The word as a list of cells, nearest the right end first. -/
def cells (a : Nat) : List Nat → List Bool
  | [] => List.replicate a true
  | b :: r => List.replicate (2 * b + 1) true ++ false :: cells a r

theorem app_ones (n : Nat) (l : List Bool) (X : Tape) : app (List.replicate n true ++ l) X = ones n (app l X) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (app (List.replicate n true ++ l) X) = _; rw [ih]; rfl

theorem cells_ok (a : Nat) (r : List Nat) : app (cells a r) blank = encL a r := by
  induction r with
  | nil => have := app_ones a [] blank; rw [List.append_nil] at this; exact this
  | cons b r ih => show app (List.replicate (2 * b + 1) true ++ false :: cells a r) blank = _
                   rw [app_ones]; show ones _ (cons false (app (cells a r) blank)) = _; rw [ih]; rfl

theorem start : steps 29520 init = some (conf (4, w0)) := by
  have h := blank_reaches trans (q := .A) (n := 29520)
    (c := ⟨true :: true :: false :: cells 4 w0, [], .B⟩) (by native_decide)
  refine Eq.trans h ?_
  show some (⟨cons true (cons true (cons false (app (cells 4 w0) blank))), blank, .B⟩ : Config) = _
  rw [cells_ok]; rfl

/-- The machine halts from blank tape if the word run from `w0` reaches a leftmost block of length 1 with no digit 0. -/
theorem halts_of_word (n : Nat) (r : List Nat) (e : iter n (4, w0) = some (1, r)) (h : NZ r) : HaltsFromBlank :=
  Rch.halts (Rch.trans ⟨_, start⟩ (iter_run n _ _ e)) (halts_word r h)

/-- The rule alone does not keep the machine from halting: the word `0 (10)^4 210`, of the same shape as the real one,
halts after 326 excursions. -/
theorem bad_halts : TM.Halts H157503.trans (conf (4, [0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0])) := by
  have h : ((iter 326 (4, [0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0])).any
      (fun w => w.1 == 1 && w.2.all (· != 0))) = true := by decide +kernel
  match e : iter 326 (4, [0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0]), h with
  | some (a, r), h =>
    rw [Option.any_some, Bool.and_eq_true] at h
    obtain rfl : a = 1 := by simpa using h.1
    exact Rch.halts (iter_run _ _ _ e) (halts_word r (fun b hb => by simpa using List.all_eq_true.1 h.2 b hb))

end H157503
