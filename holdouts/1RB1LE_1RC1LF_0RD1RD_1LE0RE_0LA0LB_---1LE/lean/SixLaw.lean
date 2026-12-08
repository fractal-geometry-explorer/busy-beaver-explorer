import OverflowLaw

/-!
# The overflow law with runs of 6 (8 December 2026)

`OverflowLaw.lean` covers overflows (left-end visits with only even runs) whose runs are 2 or 4.  A run 6 is not
a halt: the forward pass closes the current block of ones (`3w+4`) and leaves a block of a single 1 before the
next one (a timer of −1 word).  Here the sweep is proved for every overflow whose runs are 2, 4 or 6: a block 1
always has a block `3w+4` on its left (the first block is never a 1, and two runs never leave two 1s side by side),
and the pair is swept by one generated lemma (`py/sixlaw_lean.py`), leaving `(110)^w 1 0 1 1 0 1 1` instead of
`(110)^w 1 0 1 0 1`.  `overflow_law_runs6` gives the runs of the next left-end visit, `ovfF6 x`.
-/

namespace H99198

open TM

/-- a block 1 and the inner block 3w+4 on its left -/
theorem one_mid (w : Nat) (L R : Tape) :
    steps (3 * w + 29) ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))))))), .B⟩ := by
  have h0 : steps 25 ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 25 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- a block 1 and the inner block 3w+4 on its left, after the last block 2 -/
theorem one_mid_z (w : Nat) (L : Tape) :
    steps (3 * w + 39) ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))), .B⟩ := by
  have h0 : steps 35 ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 35 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- a block 1 and the first block 3w+4 on its left -/
theorem one_first (w : Nat) (R : Tape) :
    steps (3 * w + 40) ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))))))))), .E⟩ := by
  have h0 : steps 25 ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (R)))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 25 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- a block 1 and the first block 3w+4 on its left, after the last block 2 -/
theorem one_first_z (w : Nat) :
    steps (3 * w + 50) ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))), .E⟩ := by
  have h0 : steps 35 ⟨cons true (cons false (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 35 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-! ## Blocks of a single 1 -/

/-- What a block 1 and the block `3w+4` on its left leave after the context: `(110)^w 1 0 1 1 0 1 1`. -/
def midOne (w : Nat) (R : Tape) : Tape :=
  rep w [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (cons true R)))))))

/-- The same when the block `3w+4` is the first block. -/
def firstOne (w : Nat) (R : Tape) : Tape :=
  cons true (cons false (cons true (cons false (cons true (midOne w R)))))

theorem mid_one (w : Nat) (L R : Tape) :
    steps (3 * w + 29) ⟨cons true (cons false (ones (3 * w + 4) (cons false L))), ctx R, .B⟩ =
      some ⟨L, ctx (midOne w R), .B⟩ := by
  rw [ones4]; exact one_mid w L R

theorem first_one (w : Nat) (R : Tape) :
    steps (3 * w + 40) ⟨cons true (cons false (ones (3 * w + 4) blank)), ctx R, .B⟩ =
      some ⟨blank, cons false (firstOne w R), .E⟩ := by
  rw [ones4]; exact one_first w R

/-- A group of the overflow tape: an ordinary block `3w+4` (`n w`), or a block 1 with the block `3w+4` on its
left (`o w`). -/
inductive Grp
  | n (w : Nat)
  | o (w : Nat)

/-- The groups, nearest the head first, separated by single 0s, on blank tape. -/
def onesG : List Grp → Tape
  | [] => blank
  | [.n w] => ones (3 * w + 4) blank
  | [.o w] => cons true (cons false (ones (3 * w + 4) blank))
  | .n w :: g :: gs => ones (3 * w + 4) (cons false (onesG (g :: gs)))
  | .o w :: g :: gs => cons true (cons false (ones (3 * w + 4) (cons false (onesG (g :: gs)))))

def midG : Grp → Tape → Tape
  | .n w, R => midOut w R
  | .o w, R => midOne w R

def firstG : Grp → Tape → Tape
  | .n w, R => firstOut w R
  | .o w, R => firstOne w R

def sweepG : Grp → List Grp → Tape → Tape
  | g, [], R => firstG g R
  | g, h :: hs, R => sweepG h hs (midG g R)

theorem sweepG_run : ∀ (gs : List Grp) (g : Grp) (R : Tape),
    ∃ n, steps n ⟨onesG (g :: gs), ctx R, .B⟩ = some ⟨blank, cons false (sweepG g gs R), .E⟩ := by
  intro gs
  induction gs with
  | nil =>
    intro g R
    cases g with
    | n w => exact ⟨_, first_block w R⟩
    | o w => exact ⟨_, first_one w R⟩
  | cons h hs ih =>
    intro g R
    cases g with
    | n w =>
      obtain ⟨n, hn⟩ := ih h (midOut w R)
      exact ⟨_, steps_seq trans (mid_block w (onesG (h :: hs)) R) hn⟩
    | o w =>
      obtain ⟨n, hn⟩ := ih h (midOne w R)
      exact ⟨_, steps_seq trans (mid_one w (onesG (h :: hs)) R) hn⟩

/-- The tape left of the head after the forward pass: the current block `3a+2`, then the groups. -/
def tapeG (a : Nat) : List Grp → Tape
  | [] => ones (3 * a + 2) blank
  | g :: gs => ones (3 * a + 2) (cons false (onesG (g :: gs)))

/-- The tape after the overflow. -/
def ovfOutG : Nat → List Grp → Tape
  | 0, [] => ovfOut 0 []
  | a + 1, [] => ovfOut (a + 1) []
  | 0, [.n w] => ovfOut 0 [w]
  | 0, [.o w] => firstOne w (cons false (cons true blank))
  | 0, .n w :: h :: hs => sweepG h hs (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank)))))))
  | 0, .o w :: h :: hs => sweepG h hs (midOne w (cons false (cons true blank)))
  | a + 1, g :: gs => sweepG g gs (rep a [true, true, false] (cons true (cons false (cons true blank))))

theorem ovf_groups (a : Nat) (gs : List Grp) :
    ∃ n, steps n ⟨tapeG a gs, blank, .C⟩ = some ⟨blank, cons false (ovfOutG a gs), .E⟩ := by
  match a, gs with
  | 0, [] => exact ovf_blocks 0 []
  | a + 1, [] => exact ovf_blocks (a + 1) []
  | 0, [.n w] => exact ovf_blocks 0 [w]
  | 0, [.o w] =>
    have h2 := one_first_z w
    rw [← ones4] at h2
    exact ⟨_, steps_seq trans (ovf_last_zero _) h2⟩
  | 0, .n w :: h :: hs =>
    have h2 := ovf_mid_z w (onesG (h :: hs))
    rw [← ones4] at h2
    obtain ⟨n3, h3⟩ := sweepG_run hs h (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank)))))))
    exact ⟨_, steps_seq trans (ovf_last_zero _) (steps_seq trans h2 h3)⟩
  | 0, .o w :: h :: hs =>
    have h2 := one_mid_z w (onesG (h :: hs))
    rw [← ones4] at h2
    obtain ⟨n3, h3⟩ := sweepG_run hs h (midOne w (cons false (cons true blank)))
    exact ⟨_, steps_seq trans (ovf_last_zero _) (steps_seq trans h2 h3)⟩
  | a + 1, g :: gs =>
    have e : tapeG (a + 1) (g :: gs) = cons true (cons true (rep a [true, true, true]
        (cons true (cons true (cons true (cons false (onesG (g :: gs)))))))) := by
      show ones (3 * (a + 1) + 2) _ = _
      rw [show 3 * (a + 1) + 2 = 3 * a + 5 by omega, ones5]
    rw [e]
    have h1 := ovf_last_succ a (onesG (g :: gs))
    obtain ⟨n2, h2⟩ := sweepG_run gs g (rep a [true, true, false] (cons true (cons false (cons true blank))))
    exact ⟨_, steps_seq trans h1 h2⟩

/-! ## The forward pass over runs 2, 4 and 6 -/

/-- A run 2 adds three ones to the current block, a run 4 closes it, a run 6 closes it and leaves a block 1. -/
def shapeG : List Nat → Nat × List Grp → Nat × List Grp
  | [], s => s
  | r :: x, (a, gs) =>
    if r = 2 then shapeG x (a + 1, gs) else if r = 4 then shapeG x (0, .n a :: gs) else shapeG x (0, .o a :: gs)

theorem tapeG_two (a : Nat) (gs : List Grp) : ones 3 (tapeG a gs) = tapeG (a + 1) gs := by
  cases gs with
  | nil => show ones 3 (ones (3 * a + 2) blank) = ones (3 * (a + 1) + 2) blank
           rw [← ones_add, show 3 + (3 * a + 2) = 3 * (a + 1) + 2 by omega]
  | cons g gs => show ones 3 (ones (3 * a + 2) _) = ones (3 * (a + 1) + 2) _
                 rw [← ones_add, show 3 + (3 * a + 2) = 3 * (a + 1) + 2 by omega]

theorem tapeG_four (a : Nat) (gs : List Grp) :
    ones 2 (cons false (ones 2 (tapeG a gs))) = tapeG 0 (.n a :: gs) := by
  cases gs with
  | nil => show ones 2 (cons false (ones 2 (ones (3 * a + 2) blank))) = ones 2 (cons false (ones (3 * a + 4) blank))
           rw [← ones_add, show 2 + (3 * a + 2) = 3 * a + 4 by omega]
  | cons g gs => show ones 2 (cons false (ones 2 (ones (3 * a + 2) _))) = ones 2 (cons false (ones (3 * a + 4) _))
                 rw [← ones_add, show 2 + (3 * a + 2) = 3 * a + 4 by omega]

theorem tapeG_six (a : Nat) (gs : List Grp) :
    ones 2 (cons false (cons true (cons false (ones 2 (tapeG a gs))))) = tapeG 0 (.o a :: gs) := by
  cases gs with
  | nil => show ones 2 (cons false (cons true (cons false (ones 2 (ones (3 * a + 2) blank))))) =
             ones 2 (cons false (cons true (cons false (ones (3 * a + 4) blank))))
           rw [← ones_add, show 2 + (3 * a + 2) = 3 * a + 4 by omega]
  | cons g gs => show ones 2 (cons false (cons true (cons false (ones 2 (ones (3 * a + 2) _))))) =
                   ones 2 (cons false (cons true (cons false (ones (3 * a + 4) _))))
                 rw [← ones_add, show 2 + (3 * a + 2) = 3 * a + 4 by omega]

theorem img_groups : ∀ (x : List Nat) (a : Nat) (gs : List Grp), (∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6) →
    imgL x (tapeG a gs) = tapeG (shapeG x (a, gs)).1 (shapeG x (a, gs)).2 := by
  intro x
  induction x with
  | nil => intro a gs _; rfl
  | cons r x ih =>
    intro a gs h
    have hr := h r (by simp)
    have hx : ∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6 := fun r' h' => h r' (by simp [h'])
    rcases hr with rfl | rfl | rfl
    · simp only [imgL, shapeG, ite_true]
      rw [← ih (a + 1) gs hx, ← tapeG_two]; rfl
    · simp only [imgL, shapeG, show (4 = 2) = False by decide, ite_false, ite_true]
      rw [← ih 0 (.n a :: gs) hx, ← tapeG_four]; rfl
    · simp only [imgL, shapeG, show (6 = 2) = False by decide, show (6 = 4) = False by decide, ite_false]
      rw [← ih 0 (.o a :: gs) hx, ← tapeG_six]; rfl

/-! ## On lists of runs -/

def midOneL (w : Nat) (r : List Nat) : List Nat := List.replicate w 2 ++ [1, 2] ++ tailF (tailF r)

def midGL : Grp → List Nat → List Nat
  | .n w, r => midOutL w r
  | .o w, r => midOneL w r

def sweepGL : Grp → List Grp → List Nat → List Nat
  | g, [], r => [1, 1] ++ tailF (midGL g r)
  | g, h :: hs, r => sweepGL h hs (midGL g r)

/-- The runs after an overflow with runs 2, 4 and 6, from the forward pass's shape. -/
def ovfLG : Nat → List Grp → List Nat
  | 0, [] => ovfL 0 []
  | a + 1, [] => ovfL (a + 1) []
  | 0, [.n w] => ovfL 0 [w]
  | 0, [.o w] => [1, 1] ++ tailF (List.replicate w 2 ++ [1, 2, 2, 1])
  | 0, .n w :: h :: hs => sweepGL h hs (List.replicate w 2 ++ [1, 2, 1])
  | 0, .o w :: h :: hs => sweepGL h hs (List.replicate w 2 ++ [1, 2, 2, 1])
  | a + 1, g :: gs => sweepGL g gs (List.replicate a 2 ++ [1, 1])

/-- The runs of the left-end visit after an overflow whose runs are 2, 4 or 6. -/
def ovfF6 (x : List Nat) : List Nat := ovfLG (shapeG x (0, [])).1 (shapeG x (0, [])).2

theorem midOne_eq (w : Nat) (r : List Nat) : midOne w (runs r) = runs (midOneL w r) := by
  unfold midOne midOneL runs
  rw [rep_pairs, runsT_append, runsT_append, ← tailF_eq', ← tailF_eq']; rfl

theorem midG_eq (g : Grp) (r : List Nat) : midG g (runs r) = runs (midGL g r) := by
  cases g with
  | n w => exact midOut_eq w r
  | o w => exact midOne_eq w r

theorem firstG_eq (g : Grp) (r : List Nat) : firstG g (runs r) = runs ([1, 1] ++ tailF (midGL g r)) := by
  cases g with
  | n w => exact firstOut_eq w r
  | o w =>
    show firstOne w (runs r) = _
    unfold firstOne; rw [midOne_eq]; unfold runs; rw [runsT_append, ← tailF_eq']; rfl

theorem sweepG_eq : ∀ (hs : List Grp) (g : Grp) (r : List Nat), sweepG g hs (runs r) = runs (sweepGL g hs r) := by
  intro hs
  induction hs with
  | nil => intro g r; exact firstG_eq g r
  | cons h hs ih => intro g r; rw [sweepG, midG_eq, ih]; rfl

theorem runs_1221 : cons false (cons true blank) = runs [0, 1] := by
  show _ = cons false (cons true (cons false blank)); rw [cons_false_blank]

theorem ovfOutG_eq (a : Nat) (gs : List Grp) : ovfOutG a gs = runs (ovfLG a gs) := by
  match a, gs with
  | 0, [] => exact ovfOut_eq 0 []
  | a + 1, [] => exact ovfOut_eq (a + 1) []
  | 0, [.n w] => exact ovfOut_eq 0 [w]
  | 0, [.o w] =>
    show firstOne w (cons false (cons true blank)) = _
    rw [runs_1221]
    refine (firstG_eq (.o w) [0, 1]).trans ?_
    simp [midGL, midOneL, tailF, ovfLG]
  | 0, .n w :: h :: hs =>
    show sweepG h hs (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank))))))) = _
    rw [runs_121, rep_pairs, show runsT (List.replicate w 2) (runs [1, 2, 1]) = runs (List.replicate w 2 ++ [1, 2, 1])
      by unfold runs; rw [runsT_append], sweepG_eq]; rfl
  | 0, .o w :: h :: hs =>
    show sweepG h hs (midOne w (cons false (cons true blank))) = _
    rw [runs_1221, midOne_eq, sweepG_eq]
    show runs (sweepGL h hs (midOneL w [0, 1])) = runs (sweepGL h hs (List.replicate w 2 ++ [1, 2, 2, 1]))
    simp [midOneL, tailF]
  | a + 1, g :: gs =>
    show sweepG g gs (rep a [true, true, false] (cons true (cons false (cons true blank)))) = _
    rw [runs_11, rep_pairs, show runsT (List.replicate a 2) (runs [1, 1]) = runs (List.replicate a 2 ++ [1, 1])
      by unfold runs; rw [runsT_append], sweepG_eq]; rfl

/-- **The overflow law with runs of 6.** From a left-end visit whose runs are 2, 4 or 6, the machine reaches the
left-end visit with the runs `ovfF6 x`. -/
theorem overflow_law_runs6 (x : List Nat) (h : ∀ r ∈ x, r = 2 ∨ r = 4 ∨ r = 6) :
    ∃ n, steps (n + 1) (lv x) = some (lv (ovfF6 x)) := by
  have hpos : ∀ r ∈ x, 0 < r ∧ r % 2 = 0 := fun r hr => by rcases h r hr with rfl | rfl | rfl <;> decide
  obtain ⟨n1, h1⟩ := overflow_reached x hpos
  have e : imgL x (cons true (cons true blank)) = tapeG (shapeG x (0, [])).1 (shapeG x (0, [])).2 :=
    img_groups x 0 [] h
  rw [e] at h1
  obtain ⟨n2, h2⟩ := ovf_groups (shapeG x (0, [])).1 (shapeG x (0, [])).2
  rw [ovfOutG_eq] at h2
  exact ⟨n1 + n2, steps_congr trans (a := (n1 + 1) + n2) (by omega) (steps_seq trans h1 h2)⟩

end H99198
