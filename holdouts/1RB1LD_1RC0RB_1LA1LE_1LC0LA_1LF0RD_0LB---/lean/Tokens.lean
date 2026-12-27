import Machine

/-!
# The token model of 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---

At every moment the tape is read as two lists of numbers.

* Left of the head, a list `L` of gaps, nearest first: the gap `g` is `g` cells 0 and then a single 1 (`ltape`).
* Right of the head, a list `R` of blocks, nearest first: the block `b` is a cell 0 and then `b` cells 1 (`rtape`).

The run from blank tape passes through two kinds of frames, both in state A.

* `.a L n R`: the head reads a 0; the gaps `L` start left of it, and right of it come `n` cells 1 and the blocks `R`.
* `.l L k R`: the head reads a 1 while it moves left through a run of ones; the gaps `L` start left of it (a neighbour
  that is a 1 counts as a gap 0), and right of it come `k` cells 1 and the blocks `R`.

`mstep` sends each frame to the next one, with the exact number of machine steps, or to `none`.  It is defined for all
lists and it covers every case:

* `mstep_sound`: `mstep f = some (f', n)` is a run of exactly `n + 1` machine steps from `f` to `f'`;
* `mstep_none`: `mstep f = none` leads to the halting transition;
* `mstep_none_iff`: this happens exactly at a leftward frame whose first two gaps are both 1;
* `halts_iff`: the machine halts from blank tape if and only if the frames from `.a [] 0 []` reach such a frame.

Hand-written.
-/

namespace H70273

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
  /-- State A on a 0, `n` ones to its right. -/
  | a (L : List Nat) (n : Nat) (R : List Nat)
  /-- State A on a 1, moving left, `k` ones to its right. -/
  | l (L : List Nat) (k : Nat) (R : List Nat)
  deriving DecidableEq, Repr

def Fr.cfg : Fr → Config
  | .a L n R => ⟨ltape L, cons false (rep n [true] (rtape R)), .A⟩
  | .l L k R => ⟨ltape L, cons true (rep k [true] (rtape R)), .A⟩

/-- The first block, 0 beyond the last one. -/
def hd : List Nat → Nat
  | [] => 0
  | b :: _ => b

/-- State A on the first cell of the gaps `L`. -/
def enter : List Nat → Nat → List Nat → Fr
  | [], k, R => .a [] k R
  | 0 :: L, k, R => .l L k R
  | (g + 1) :: L, k, R => .a (g :: L) k R

/-- One more 0 in front of the first gap. -/
def widen : List Nat → List Nat
  | [] => []
  | g :: L => (g + 1) :: L

/-- One token rule and its number of machine steps less one. -/
def mstep : Fr → Option (Fr × Nat)
  | .a L n R => some (.l (List.replicate (hd R) 0 ++ n :: L) (1 + hd R.tail) R.tail.tail, n + 5 * hd R + 2)
  | .l [] k R => some (.a [] (k + 3) R, 2)
  | .l (0 :: L) k R => some (enter L 0 ((k + 1) :: R), 1)
  | .l ((g + 2) :: L) k R => some (enter (g :: L) (k + 3) R, 2)
  | .l (1 :: []) k R => some (.l [] (k + 5) R, 6)
  | .l (1 :: 0 :: L) k R => some (.a L 0 ((k + 2) :: R), 4)
  | .l (1 :: 1 :: _) _ _ => none
  | .l (1 :: 2 :: L) k R => some (.a (widen L) 0 ((k + 3) :: R), 9)
  | .l (1 :: (g + 3) :: L) k R => some (.l (g :: L) (k + 5) R, 6)

theorem rtape_hd (R : List Nat) : rtape R = cons false (rep (hd R) [true] (rtape R.tail)) := by
  cases R with
  | nil => exact cons_false_blank.symm
  | cons b R => rfl

theorem ltape_nil : ltape [] = cons false (cons false (cons false blank)) := by
  rw [cons_false_blank, cons_false_blank, cons_false_blank]; rfl

theorem ltape_widen (L : List Nat) : cons false (ltape L) = ltape (widen L) := by
  cases L with
  | nil => exact cons_false_blank
  | cons g L => rfl

theorem enter_cfg (L : List Nat) (k : Nat) (R : List Nat) :
    (enter L k R).cfg = ⟨TM.tail (ltape L), cons (ltape L 0) (rep k [true] (rtape R)), .A⟩ := by
  cases L with
  | nil => rfl
  | cons g L => cases g <;> rfl

theorem ltape_zeros (b : Nat) (L : List Nat) : ltape (List.replicate b 0 ++ L) = rep b [true] (ltape L) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show cons true (ltape (List.replicate b 0 ++ L)) = cons true (rep b [true] (ltape L))
    rw [ih]

/-- B sweeps right over ones and turns them into zeros. -/
theorem sweep (n : Nat) (L R : Tape) :
    steps n ⟨L, rep n [true] R, .B⟩ = some ⟨rep n [false] L, R, .B⟩ := by
  have h := cross_r trans (s := 1) (q := .B) (u := []) (w := [true]) (v := [false]) (fun _ _ => rfl) n L R
  rwa [Nat.mul_one] at h

/-- C moves right through ones behind a 1, five steps a cell. -/
theorem crawl (b : Nat) (L R : Tape) :
    steps (b * 5) ⟨cons true L, rep b [true] R, .C⟩ = some ⟨cons true (rep b [true] L), R, .C⟩ :=
  cross_r trans (s := 5) (q := .C) (u := [true]) (w := [true]) (v := [true]) (fun _ _ => rfl) b L R

/-- The rule at a 0: the ones right of the head become a gap, and the next block becomes a run of ones left of it. -/
theorem push (n b x : Nat) (L : List Nat) (T : Tape) :
    steps (n + 5 * b + 3) ⟨ltape L, cons false (rep n [true] (cons false (rep b [true] (cons false (rep x [true] T))))), .A⟩ =
      some ⟨ltape (List.replicate b 0 ++ n :: L), cons true (rep (1 + x) [true] T), .A⟩ := by
  have h0 : steps 1 ⟨ltape L, cons false (rep n [true] (cons false (rep b [true] (cons false (rep x [true] T))))), .A⟩ =
      some ⟨cons true (ltape L), rep n [true] (cons false (rep b [true] (cons false (rep x [true] T)))), .B⟩ := rfl
  have h1 := sweep n (cons true (ltape L)) (cons false (rep b [true] (cons false (rep x [true] T))))
  have h2 : steps 1 ⟨rep n [false] (cons true (ltape L)), cons false (rep b [true] (cons false (rep x [true] T))), .B⟩ =
      some ⟨cons true (rep n [false] (cons true (ltape L))), rep b [true] (cons false (rep x [true] T)), .C⟩ := rfl
  have h3 := crawl b (rep n [false] (cons true (ltape L))) (cons false (rep x [true] T))
  have h4 : steps 1 ⟨cons true (rep b [true] (rep n [false] (cons true (ltape L)))), cons false (rep x [true] T), .C⟩ =
      some ⟨rep b [true] (rep n [false] (cons true (ltape L))), cons true (rep (x + 1) [true] T), .A⟩ := rfl
  rw [ltape_zeros, Nat.add_comm 1 x]
  exact steps_congr trans (a := 1 + (n + (1 + (b * 5 + 1)))) (by omega)
    (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))))

/-- Every rule is an exact run of the machine. -/
theorem mstep_sound {f f' : Fr} {n : Nat} (h : mstep f = some (f', n)) :
    steps (n + 1) f.cfg = some f'.cfg := by
  unfold mstep at h
  split at h
  · rename_i L n R
    cases h
    have e : (Fr.a L n R).cfg = ⟨ltape L, cons false (rep n [true] (cons false (rep (hd R) [true]
        (cons false (rep (hd R.tail) [true] (rtape R.tail.tail)))))), .A⟩ := by
      show (⟨ltape L, cons false (rep n [true] (rtape R)), .A⟩ : Config) = _
      rw [rtape_hd R, rtape_hd R.tail]
    rw [e]
    exact push n (hd R) (hd R.tail) L (rtape R.tail.tail)
  · rename_i k R
    cases h
    show steps 3 ⟨ltape [], cons true (rep k [true] (rtape R)), .A⟩ = _
    rw [ltape_nil]; rfl
  · cases h; rw [enter_cfg]; rfl
  · cases h; rw [enter_cfg]; rfl
  · rename_i k R
    cases h
    show steps 7 ⟨cons false (cons true (ltape [])), cons true (rep k [true] (rtape R)), .A⟩ = _
    rw [ltape_nil]; rfl
  · cases h; rfl
  · cases h
  · rename_i L k R
    cases h
    show _ = some (⟨ltape (widen L), cons false (rtape ((k + 3) :: R)), .A⟩ : Config)
    rw [← ltape_widen]; rfl
  · cases h; rfl

/-- `mstep` is undefined exactly at a leftward frame whose first two gaps are both 1. -/
theorem mstep_none_iff (f : Fr) : mstep f = none ↔ ∃ L k R, f = .l (1 :: 1 :: L) k R := by
  constructor
  · intro h
    unfold mstep at h
    split at h
    case h_7 L k R => exact ⟨L, k, R, rfl⟩
    all_goals cases h
  · rintro ⟨L, k, R, rfl⟩
    rfl

/-- There the machine runs four more steps and halts: state F reads a 1. -/
theorem mstep_none {f : Fr} (h : mstep f = none) :
    ∃ c, steps 4 f.cfg = some c ∧ step c = none := by
  obtain ⟨L, k, R, rfl⟩ := (mstep_none_iff f).1 h
  exact ⟨_, rfl, rfl⟩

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
reaches a leftward frame whose first two gaps are both 1. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, run k f0 = none := by
  have h := halts_iff_from f0
  rwa [f0_cfg] at h

end H70273
