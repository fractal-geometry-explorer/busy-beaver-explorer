import Machine

/-!
# The token model of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

At every moment the tape is read as two lists of numbers.

* Left of the head, a list `L` of gaps, nearest first: the gap `g` is `g` cells 0 and then a single 1 (`ltape`).
* Right of the head, a list `R` of blocks, nearest first: the block `b` is a cell 0 and then `b` cells 1 (`rtape`).

The run from blank tape passes through two kinds of frames.

* `.a L p R`: state A reads a 0; the gaps `L` start left of the head, and right of it come `p` cells 1 and the blocks
  `R`.
* `.e L k R`: state E is on the first cell of the gaps `L`; right of it come `k` cells 1 and the blocks `R`.

`mstep` sends each frame to the next one, with the exact number of machine steps, or to `none`.  It is defined for all
lists and it covers every case:

* `mstep_sound`: `mstep f = some (f', n)` is a run of exactly `n + 1` machine steps from `f` to `f'`;
* `mstep_none`: `mstep f = none` leads to the halting transition;
* `mstep_none_iff`: this happens exactly at an E frame whose first gap is 1 and whose second gap is not 0 (at least 1,
  or the blank tape beyond the last gap);
* `halts_iff`: the machine halts from blank tape if and only if the frames from `.a [] 0 []` reach such a frame.

Hand-written.
-/

namespace H5088

open TM

/-- The left tape: gap `g` is `g` zeros and a 1. -/
def ltape : List Nat → Tape
  | [] => blank
  | g :: L => rep g [false] (cons true (ltape L))

/-- The right tape: block `b` is a 0 and `b` ones. -/
def rtape : List Nat → Tape
  | [] => blank
  | b :: R => cons false (rep b [true] (rtape R))

inductive Fr where
  /-- State A on a 0, `p` ones to its right. -/
  | a (L : List Nat) (p : Nat) (R : List Nat)
  /-- State E on the first cell of the left tape, `k` ones to its right. -/
  | e (L : List Nat) (k : Nat) (R : List Nat)
  deriving DecidableEq, Repr

def Fr.cfg : Fr → Config
  | .a L p R => ⟨ltape L, cons false (rep p [true] (rtape R)), .A⟩
  | .e L k R => ⟨TM.tail (ltape L), cons (ltape L 0) (rep k [true] (rtape R)), .E⟩

/-- The first block, 0 beyond the last one. -/
def hd : List Nat → Nat
  | [] => 0
  | b :: _ => b

/-- One token rule and its number of machine steps less one. -/
def mstep : Fr → Option (Fr × Nat)
  | .a L (p + 1) R => some (.a (0 :: L) p R, 2)
  | .a L 0 [] => some (.e L 4 [], 12)
  | .a L 0 (0 :: R) =>
    match hd R with
    | 0 => some (.e L (4 + hd R.tail) R.tail.tail, 12)
    | b + 1 => some (.a (b :: L) (3 + hd R.tail) R.tail.tail, b + 12)
  | .a L 0 (1 :: R) => some (.e L (4 + hd R) R.tail, 8)
  | .a L 0 ((b + 2) :: R) => some (.a (b :: L) (3 + hd R) R.tail, b + 8)
  | .e [] k R => some (.a [] 1 (k :: R), 1)
  | .e (0 :: []) k R => some (.a [] 0 (k :: R), 0)
  | .e (0 :: 0 :: L) k R => some (.e L 1 (k :: R), 1)
  | .e (0 :: (g + 1) :: L) k R => some (.a (g :: L) 0 (k :: R), 0)
  | .e (1 :: 0 :: L) k R => some (.a (0 :: L) (k + 1) R, 4)
  | .e (1 :: _) _ _ => none
  | .e (2 :: L) k R => some (.e L 2 (k :: R), 2)
  | .e ((g + 3) :: L) k R => some (.a (g :: L) 1 (k :: R), 1)

theorem rtape_hd (R : List Nat) : rtape R = cons false (rep (hd R) [true] (rtape R.tail)) := by
  cases R with
  | nil => exact cons_false_blank.symm
  | cons b R => rfl

theorem ltape_nil : ltape [] = cons false (cons false (cons false blank)) := by
  rw [cons_false_blank, cons_false_blank, cons_false_blank]; rfl

/-- D sweeps right over ones and turns them into zeros. -/
theorem sweep (b : Nat) (L R : Tape) :
    steps b ⟨L, rep b [true] R, .D⟩ = some ⟨rep b [false] L, R, .D⟩ := by
  have h := cross_r trans (s := 1) (q := .D) (u := []) (w := [true]) (v := [false]) (fun _ _ => rfl) b L R
  rwa [Nat.mul_one] at h

/-- D sweeps a block of `b + 1` ones, and the turn at its far end leaves `b` zeros and `x + 3` ones. -/
theorem eatD (b x : Nat) (L R : Tape) :
    steps (b + 4) ⟨cons false (cons true L), rep (b + 1) [true] (cons false (rep x [true] R)), .D⟩ =
      some ⟨TM.tail (rep b [false] (cons true L)),
        cons (rep b [false] (cons true L) 0) (rep (x + 3) [true] R), .A⟩ := by
  have h1 := sweep (b + 1) (cons false (cons true L)) (cons false (rep x [true] R))
  have e : rep (b + 1) [false] (cons false (cons true L)) =
      cons false (cons false (rep b [false] (cons true L))) :=
    rep_app_comm (b + 1) [false] (cons true L)
  rw [e] at h1
  have h2 : steps 3 ⟨cons false (cons false (rep b [false] (cons true L))), cons false (rep x [true] R), .D⟩ =
      some ⟨TM.tail (rep b [false] (cons true L)),
        cons (rep b [false] (cons true L) 0) (rep (x + 3) [true] R), .A⟩ := rfl
  exact steps_congr trans (a := (b + 1) + 3) (by omega) (steps_seq trans h1 h2)

theorem eatD1 (x : Nat) (L R : List Nat) :
    steps 5 ⟨cons false (cons true (ltape L)), cons true (cons false (rep x [true] (rtape R))), .D⟩ =
      some (Fr.e L (4 + x) R).cfg := by
  rw [Nat.add_comm 4 x]
  exact steps_seq trans (eatD 0 x (ltape L) (rtape R)) (b := 1) rfl

theorem eatD2 (b x : Nat) (L R : List Nat) :
    steps (b + 5) ⟨cons false (cons true (ltape L)), cons true (rep (b + 1) [true] (cons false (rep x [true] (rtape R)))), .D⟩ =
      some (Fr.a (b :: L) (3 + x) R).cfg := by
  rw [Nat.add_comm 3 x]
  exact steps_congr trans (a := (b + 1) + 4) (by omega) (eatD (b + 1) x (ltape L) (rtape R))

/-- A 0 behind the head's 0: the cell between them joins the ones after it. -/
theorem start0 (T : Tape) (L : Tape) :
    steps 8 ⟨L, cons false (cons false (cons false T)), .A⟩ = some ⟨cons false (cons true L), cons true T, .D⟩ := rfl

theorem start1 (T : Tape) (L : Tape) :
    steps 4 ⟨L, cons false (cons false (cons true T)), .A⟩ = some ⟨cons false (cons true L), cons true T, .D⟩ := rfl

/-- Every rule is an exact run of the machine. -/
theorem mstep_sound {f f' : Fr} {n : Nat} (h : mstep f = some (f', n)) :
    steps (n + 1) f.cfg = some f'.cfg := by
  unfold mstep at h
  split at h
  · cases h; rfl
  · cases h
    rename_i L
    have e : (Fr.a L 0 []).cfg = ⟨ltape L, cons false (cons false (cons false (cons false (rep 0 [true] (rtape []))))), .A⟩ := by
      show (⟨ltape L, cons false blank, .A⟩ : Config) = ⟨ltape L, cons false (cons false (cons false (cons false blank))), .A⟩
      simp only [cons_false_blank]
    rw [e]
    exact steps_congr trans (a := 8 + 5) rfl (steps_seq trans (start0 _ _) (eatD1 0 L []))
  · rename_i L R
    have e : (Fr.a L 0 (0 :: R)).cfg = ⟨ltape L, cons false (cons false (cons false (rep (hd R) [true]
        (cons false (rep (hd R.tail) [true] (rtape R.tail.tail)))))), .A⟩ := by
      show (⟨ltape L, cons false (cons false (rtape R)), .A⟩ : Config) = _
      rw [rtape_hd R, rtape_hd R.tail]
    rw [e]
    split at h
    · rename_i h0
      cases h; rw [h0]
      exact steps_congr trans (a := 8 + 5) rfl (steps_seq trans (start0 _ _) (eatD1 (hd R.tail) L R.tail.tail))
    · rename_i b h0
      cases h; rw [h0]
      exact steps_congr trans (a := 8 + (b + 5)) (by omega) (steps_seq trans (start0 _ _) (eatD2 b (hd R.tail) L R.tail.tail))
  · rename_i L R
    cases h
    have e : (Fr.a L 0 (1 :: R)).cfg = ⟨ltape L, cons false (cons false (cons true
        (cons false (rep (hd R) [true] (rtape R.tail))))), .A⟩ := by
      show (⟨ltape L, cons false (cons false (cons true (rtape R))), .A⟩ : Config) = _
      rw [rtape_hd R]
    rw [e]
    exact steps_congr trans (a := 4 + 5) rfl (steps_seq trans (start1 _ _) (eatD1 (hd R) L R.tail))
  · rename_i L b R
    cases h
    have e : (Fr.a L 0 ((b + 2) :: R)).cfg = ⟨ltape L, cons false (cons false (cons true (rep (b + 1) [true]
        (cons false (rep (hd R) [true] (rtape R.tail)))))), .A⟩ := by
      show (⟨ltape L, cons false (cons false (rep (b + 2) [true] (rtape R))), .A⟩ : Config) = _
      rw [rtape_hd R]; rfl
    rw [e]
    exact steps_congr trans (a := 4 + (b + 5)) (by omega) (steps_seq trans (start1 _ _) (eatD2 b (hd R) L R.tail))
  · rename_i k R
    cases h
    show steps 2 ⟨TM.tail (ltape []), cons (ltape [] 0) (rep k [true] (rtape R)), .E⟩ = _
    rw [ltape_nil]; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h
  · cases h; rfl
  · cases h; rfl

/-- The second gap is not 0: the cell behind the first gap's 1 is blank. -/
def Free : List Nat → Prop
  | 0 :: _ => False
  | _ => True

/-- `mstep` is undefined exactly at an E frame whose first gap is 1 and whose second gap is not 0. -/
theorem mstep_none_iff (f : Fr) : mstep f = none ↔ ∃ L k R, f = .e (1 :: L) k R ∧ Free L := by
  constructor
  · intro h
    unfold mstep at h
    split at h
    case h_11 L k R hne =>
      refine ⟨L, k, R, rfl, ?_⟩
      cases L with
      | nil => trivial
      | cons g L =>
        cases g with
        | zero => exact absurd rfl (hne L)
        | succ g => trivial
    all_goals (first | cases h | (split at h <;> cases h))
  · rintro ⟨L, k, R, rfl, hf⟩
    cases L with
    | nil => rfl
    | cons g L =>
      cases g with
      | zero => exact absurd hf id
      | succ g => rfl

/-- There the machine runs four more steps and halts: state F reads a 0. -/
theorem mstep_none {f : Fr} (h : mstep f = none) :
    ∃ c, steps 4 f.cfg = some c ∧ step c = none := by
  obtain ⟨L, k, R, rfl, hf⟩ := (mstep_none_iff f).1 h
  cases L with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons g L =>
    cases g with
    | zero => exact absurd hf id
    | succ g => exact ⟨_, rfl, rfl⟩

/-! ## The run -/

/-- `k` token rules, with the machine steps they take. -/
def run : Nat → Fr → Option (Fr × Nat)
  | 0, f => some (f, 0)
  | k + 1, f =>
    match mstep f with
    | none => none
    | some (f', n) =>
      match run k f' with
      | none => none
      | some (f'', t) => some (f'', n + 1 + t)

theorem run_sound : ∀ (k : Nat) {f f' : Fr} {t : Nat}, run k f = some (f', t) → k ≤ t ∧ steps t f.cfg = some f'.cfg
  | 0, f, f', t, h => by cases h; exact ⟨Nat.le_refl 0, rfl⟩
  | k + 1, f, f', t, h => by
    unfold run at h
    split at h
    · cases h
    · rename_i f₁ n h₁
      split at h
      · cases h
      · rename_i f₂ t₂ h₂
        cases h
        obtain ⟨hk, hs⟩ := run_sound k h₂
        exact ⟨by omega, steps_seq trans (mstep_sound h₁) hs⟩

theorem run_none : ∀ (k : Nat) {f : Fr}, run k f = none → TM.Halts trans f.cfg
  | 0, f, h => by cases h
  | k + 1, f, h => by
    unfold run at h
    split at h
    · rename_i h₁
      obtain ⟨c, h2, h3⟩ := mstep_none h₁
      exact ⟨4, c, h2, h3⟩
    · rename_i f₁ n h₁
      split at h
      · rename_i h₂
        obtain ⟨m, c, h3, h4⟩ := run_none k h₂
        exact ⟨n + 1 + m, c, steps_seq trans (mstep_sound h₁) h3, h4⟩
      · cases h

/-- From any frame, the machine halts if and only if its token run ends. -/
theorem halts_iff_from (f : Fr) : TM.Halts trans f.cfg ↔ ∃ k, run k f = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => not_halts_of_forall trans ?_ hh
    refine forall_of_unbounded trans (fun m => ∃ c, steps m f.cfg = some c) (fun k => ?_) (fun _ h => h)
    cases e : run k f with
    | none => exact absurd ⟨k, e⟩ hno
    | some x => exact ⟨x.2, (run_sound k e).1, _, (run_sound k e).2⟩
  · rintro ⟨k, h⟩
    exact run_none k h

/-- The blank tape is the frame with no gaps, no ones and no blocks. -/
def f0 : Fr := .a [] 0 []

theorem f0_cfg : f0.cfg = init := by
  show (⟨blank, cons false blank, .A⟩ : Config) = ⟨blank, blank, .A⟩
  rw [cons_false_blank]

/-- The machine halts from blank tape if and only if the token run from the empty frame ends, that is (`mstep_none_iff`)
reaches an E frame whose first gap is 1 and whose second gap is not 0. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, run k f0 = none := by
  have h := halts_iff_from f0
  rwa [f0_cfg] at h

end H5088
