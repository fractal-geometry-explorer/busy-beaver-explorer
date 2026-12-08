import RoundLaw

/-!
# The overflow law for runs 2 and 4 (7 December 2026)

Generated block lemmas (`py/overflowlaw.py`, by `tools/py/bbtools/symtm.py`) and, by hand, the induction over the
blocks.

When every run of a left-end visit is even, the round's forward pass runs off the right end of the tape
(`overflow_reached` in `RoundLaw.lean`).  If every run is 2 or 4, the left part is then a list of blocks of ones
separated by single 0s: going right, the first and every inner block has `3w+4` ones, the last `3a+2`.  The head
turns at the right end and sweeps left once, block by block, arriving at the 0 left of each block in state B with
`0 0 1 1 0` to its right; each block `3w+4` becomes `0 1 1 0 (110)^w 1 0 1 0 1` (the pieces of the counter), and the
sweep ends at the next left-end visit.  `overflow_law` states it for every list of runs 2 and 4.  So from such a
visit the machine does not halt before the next left-end visit, and `ovfF` gives that visit's runs.
-/

namespace H99198

open TM

/-- last block 2 -/
theorem ovf_last_zero (L : Tape) :
    steps (5) ⟨cons true (cons true (cons false (L))), blank, .C⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ := by
  have h0 : steps 5 ⟨cons true (cons true (cons false (L))), blank, .C⟩ = some ⟨L, cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ := rfl
  exact steps_congr trans (a := 5) (by omega) (h0)


/-- last block 3w+5 -/
theorem ovf_last_succ (w : Nat) (L : Tape) :
    steps (3 * w + 8) ⟨cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))), blank, .C⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (blank))))))))), .B⟩ := by
  have h0 : steps 4 ⟨cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))))), blank, .C⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (blank)))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (blank)))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (blank))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (blank))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (blank))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (blank))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 4 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- interior block 3w+4 -/
theorem ovf_mid (w : Nat) (L R : Tape) :
    steps (3 * w + 15) ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R))))))))))), .B⟩ := by
  have h0 : steps 11 ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons false (cons true (R))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 11 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- interior block 3w+4 after the last block 2 -/
theorem ovf_mid_z (w : Nat) (L : Tape) :
    steps (3 * w + 17) ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))), .B⟩ := by
  have h0 : steps 13 ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L)))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (cons false (L))))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))), .E⟩ = some ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (cons false (L))))) (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))
  have h2 : steps 4 ⟨cons true (cons true (cons true (cons false (L)))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))), .E⟩ = some ⟨L, cons false (cons false (cons true (cons true (cons false (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))))))), .B⟩ := rfl
  exact steps_congr trans (a := 13 + ((w) * 3 + (4))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- first block -/
theorem ovf_first (w : Nat) (R : Tape) :
    steps (3 * w + 26) ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R)))))))))))), .E⟩ := by
  have h0 : steps 11 ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))), cons false (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons false (cons true (R)))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons false (cons true (R))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons false (cons true (R)))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 11 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- first block after the last block 2 -/
theorem ovf_first_z (w : Nat) :
    steps (3 * w + 28) ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))), .E⟩ := by
  have h0 : steps 13 ⟨cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank))))), cons false (cons false (cons true (cons false (cons true (blank))))), .B⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank)))))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 13 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))


/-- no run 4, no run 2 -/
theorem ovf_single_zero :
    steps (18) ⟨cons true (cons true (blank)), blank, .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))), .E⟩ := by
  have h0 : steps 18 ⟨cons true (cons true (blank)), blank, .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons true (cons false (cons true (blank))))))), .E⟩ := rfl
  exact steps_congr trans (a := 18) (by omega) (h0)


/-- no run 4: one block 3w+5 -/
theorem ovf_single (w : Nat) :
    steps (3 * w + 19) ⟨cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))), blank, .C⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (blank)))))))))), .E⟩ := by
  have h0 : steps 4 ⟨cons true (cons true (rep (w) [true, true, true] (cons true (cons true (cons true (blank)))))), blank, .C⟩ = some ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (blank)))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, true, false] R), .E⟩ := fun _ _ => rfl
  have h1 : steps ((w) * 3) ⟨rep (w) [true, true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (blank)))), .E⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (blank))))), .E⟩ :=
    cross_l trans c1 (w) (cons true (cons true (cons true (blank)))) (cons true (cons false (cons true (blank))))
  have h2 : steps 15 ⟨cons true (cons true (cons true (blank))), cons true (rep (w) [true, true, false] (cons true (cons false (cons true (blank))))), .E⟩ = some ⟨blank, cons false (cons true (cons false (cons true (cons false (cons true (rep (w) [true, true, false] (cons true (cons false (cons true (blank)))))))))), .E⟩ := rfl
  exact steps_congr trans (a := 4 + ((w) * 3 + (15))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (h2)))



/-! ## The induction over the blocks -/

/-- `n` ones in front of `X`. -/
def ones (n : Nat) (X : Tape) : Tape := rep n [true] X

theorem ones_succ (n : Nat) (X : Tape) : ones (n + 1) X = cons true (ones n X) := rfl

theorem ones_add (a b : Nat) (X : Tape) : ones (a + b) X = ones a (ones b X) := rep_add a b [true] X

theorem rep3 (w : Nat) (X : Tape) : rep w [true, true, true] X = ones (3 * w) X := by
  induction w with
  | zero => rfl
  | succ w ih => rw [rep_succ, ih, show 3 * (w + 1) = (3 * w + 2) + 1 by omega]; rfl

theorem ones4 (w : Nat) (X : Tape) :
    ones (3 * w + 4) X = cons true (rep w [true, true, true] (cons true (cons true (cons true X)))) := by
  rw [rep3, show cons true (cons true (cons true X)) = ones 3 X from rfl, ← ones_add]; rfl

theorem ones5 (w : Nat) (X : Tape) :
    ones (3 * w + 5) X = cons true (cons true (rep w [true, true, true] (cons true (cons true (cons true X))))) := by
  rw [rep3, show cons true (cons true (cons true X)) = ones 3 X from rfl, ← ones_add]; rfl

/-- The blocks of ones `cs`, nearest the head first, separated by single 0s, on blank tape. -/
def onesL : List Nat → Tape
  | [] => blank
  | [c] => ones c blank
  | c :: d :: cs => ones c (cons false (onesL (d :: cs)))

/-- The context to the right of the head at each block: `0 0 1 1 0`. -/
def ctx (R : Tape) : Tape := cons false (cons false (cons true (cons true (cons false R))))

/-- The context after a last block of 2. -/
def ctxZ : Tape := cons false (cons false (cons true (cons false (cons true blank))))

/-- What an inner block `3w+4` leaves after the context: `(110)^w 1 0 1 0 1`. -/
def midOut (w : Nat) (R : Tape) : Tape :=
  rep w [true, true, false] (cons true (cons false (cons true (cons false (cons true R)))))

/-- What the first block `3w+4` leaves after the 0 of the left-end visit. -/
def firstOut (w : Nat) (R : Tape) : Tape :=
  cons true (cons false (cons true (cons false (cons true (midOut w R)))))

theorem mid_block (w : Nat) (L R : Tape) :
    steps (3 * w + 15) ⟨ones (3 * w + 4) (cons false L), ctx R, .B⟩ = some ⟨L, ctx (midOut w R), .B⟩ := by
  rw [ones4]; exact ovf_mid w L R

theorem first_block (w : Nat) (R : Tape) :
    steps (3 * w + 26) ⟨ones (3 * w + 4) blank, ctx R, .B⟩ = some ⟨blank, cons false (firstOut w R), .E⟩ := by
  rw [ones4]; exact ovf_first w R

/-- The sweep over the inner and first blocks. -/
def sweepOut : Nat → List Nat → Tape → Tape
  | w, [], R => firstOut w R
  | w, v :: vs, R => sweepOut v vs (midOut w R)

theorem sweep : ∀ (ws : List Nat) (w : Nat) (R : Tape),
    ∃ n, steps n ⟨onesL ((3 * w + 4) :: ws.map (fun v => 3 * v + 4)), ctx R, .B⟩ =
      some ⟨blank, cons false (sweepOut w ws R), .E⟩ := by
  intro ws
  induction ws with
  | nil => intro w R; exact ⟨_, first_block w R⟩
  | cons v vs ih =>
    intro w R
    obtain ⟨n, h⟩ := ih v (midOut w R)
    exact ⟨_, steps_seq trans (mid_block w _ R) h⟩

/-- The tape after the overflow, from the last block's weight `a` (it has `3a+2` ones) and the inner and first
blocks' weights `ws` (nearest first, `3w+4` ones each). -/
def ovfOut : Nat → List Nat → Tape
  | 0, [] => cons true (cons false (cons true (cons true (cons false (cons true blank)))))
  | a + 1, [] => cons true (cons false (cons true (cons false (cons true
      (rep a [true, true, false] (cons true (cons false (cons true blank))))))))
  | 0, [w] => cons true (cons false (cons true (cons false (cons true (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank)))))))))))
  | 0, w :: v :: vs => sweepOut v vs (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank)))))))
  | a + 1, w :: vs => sweepOut w vs (rep a [true, true, false] (cons true (cons false (cons true blank))))

theorem ovf_blocks (a : Nat) (ws : List Nat) :
    ∃ n, steps n ⟨onesL ((3 * a + 2) :: ws.map (fun v => 3 * v + 4)), blank, .C⟩ =
      some ⟨blank, cons false (ovfOut a ws), .E⟩ := by
  match a, ws with
  | 0, [] => exact ⟨_, ovf_single_zero⟩
  | a + 1, [] =>
    have e : onesL ((3 * (a + 1) + 2) :: ([] : List Nat).map (fun v => 3 * v + 4)) = cons true (cons true (rep a [true, true, true]
        (cons true (cons true (cons true blank))))) := by
      show ones (3 * (a + 1) + 2) blank = _
      rw [show 3 * (a + 1) + 2 = 3 * a + 5 by omega, ones5]
    rw [e]; exact ⟨_, ovf_single a⟩
  | 0, [w] =>
    have e : onesL ((3 * 0 + 2) :: [w].map (fun v => 3 * v + 4)) = cons true (cons true (cons false (ones (3 * w + 4) blank))) := rfl
    rw [e]
    have h2 := ovf_first_z w
    rw [← ones4] at h2
    exact ⟨_, steps_seq trans (ovf_last_zero _) h2⟩
  | 0, w :: v :: vs =>
    have e : onesL ((3 * 0 + 2) :: (w :: v :: vs).map (fun v => 3 * v + 4)) =
        cons true (cons true (cons false (ones (3 * w + 4) (cons false
          (onesL ((3 * v + 4) :: vs.map (fun v => 3 * v + 4))))))) := rfl
    rw [e]
    have h2 := ovf_mid_z w (onesL ((3 * v + 4) :: vs.map (fun v => 3 * v + 4)))
    rw [← ones4] at h2
    obtain ⟨n3, h3⟩ := sweep vs v (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank)))))))
    exact ⟨_, steps_seq trans (ovf_last_zero _) (steps_seq trans h2 h3)⟩
  | a + 1, w :: vs =>
    have e : onesL ((3 * (a + 1) + 2) :: (w :: vs).map (fun v => 3 * v + 4)) =
        cons true (cons true (rep a [true, true, true] (cons true (cons true (cons true (cons false
          (onesL ((3 * w + 4) :: vs.map (fun v => 3 * v + 4))))))))) := by
      show ones (3 * (a + 1) + 2) _ = _
      rw [show 3 * (a + 1) + 2 = 3 * a + 5 by omega, ones5]
    rw [e]
    have h1 := ovf_last_succ a (onesL ((3 * w + 4) :: vs.map (fun v => 3 * v + 4)))
    obtain ⟨n2, h2⟩ := sweep vs w (rep a [true, true, false] (cons true (cons false (cons true blank))))
    exact ⟨_, steps_seq trans h1 h2⟩

/-! ## From the runs of the left-end visit -/

/-- The blocks after the forward pass over runs 2 and 4, as (weight of the last block, weights of the others,
nearest first): a run 2 adds three ones to the last block, a run 4 closes it and starts a new one. -/
def ovfShape : List Nat → Nat × List Nat → Nat × List Nat
  | [], s => s
  | r :: x, (a, ws) => if r = 2 then ovfShape x (a + 1, ws) else ovfShape x (0, a :: ws)

def blocksOf (s : Nat × List Nat) : List Nat := (3 * s.1 + 2) :: s.2.map (fun v => 3 * v + 4)

theorem onesL_cons (c d : Nat) (ds : List Nat) : onesL (c :: d :: ds) = ones c (cons false (onesL (d :: ds))) := rfl

theorem onesL_head (c : Nat) (cs : List Nat) (k : Nat) :
    ones k (onesL (c :: cs)) = onesL ((k + c) :: cs) := by
  cases cs with
  | nil => show ones k (ones c blank) = ones (k + c) blank; rw [ones_add]
  | cons d ds => rw [onesL_cons, onesL_cons, ← ones_add]

theorem img_blocks : ∀ (x : List Nat) (s : Nat × List Nat), (∀ r ∈ x, r = 2 ∨ r = 4) →
    imgL x (onesL (blocksOf s)) = onesL (blocksOf (ovfShape x s)) := by
  intro x
  induction x with
  | nil => intro s _; rfl
  | cons r x ih =>
    intro ⟨a, ws⟩ h
    have hr := h r (by simp)
    have hx : ∀ r ∈ x, r = 2 ∨ r = 4 := fun r' h' => h r' (by simp [h'])
    rcases hr with rfl | rfl
    · simp only [imgL, ovfShape, ite_true]
      rw [← ih (a + 1, ws) hx]
      congr 1
      show ones 3 (onesL (blocksOf (a, ws))) = _
      rw [blocksOf, onesL_head]; simp only [blocksOf]; congr 2; omega
    · simp only [imgL, ovfShape, show (4 = 2) = False by decide, ite_false]
      rw [← ih (0, a :: ws) hx]
      congr 1
      show ones 2 (cons false (ones 2 (onesL (blocksOf (a, ws))))) = _
      rw [blocksOf, onesL_head]
      simp only [blocksOf, List.map_cons]
      rw [onesL_cons, show 2 + (3 * a + 2) = 3 * a + 4 by omega]

/-- **The overflow law.** From a left-end visit whose runs are all 2 or 4, the machine reaches the next left-end
visit, with the tape `ovfOut a ws` for the block weights `(a, ws) = ovfShape x (0, [])`. -/
theorem overflow_law (x : List Nat) (h : ∀ r ∈ x, r = 2 ∨ r = 4) :
    ∃ n, steps (n + 1) (lv x) = some ⟨blank, cons false (ovfOut (ovfShape x (0, [])).1 (ovfShape x (0, [])).2), .E⟩ := by
  have hpos : ∀ r ∈ x, 0 < r ∧ r % 2 = 0 := fun r hr => by rcases h r hr with rfl | rfl <;> decide
  obtain ⟨n1, h1⟩ := overflow_reached x hpos
  have e : imgL x (cons true (cons true blank)) = onesL (blocksOf (ovfShape x (0, []))) :=
    img_blocks x (0, []) h
  rw [e] at h1
  obtain ⟨n2, h2⟩ := ovf_blocks (ovfShape x (0, [])).1 (ovfShape x (0, [])).2
  exact ⟨n1 + n2, steps_congr trans (a := (n1 + 1) + n2) (by omega) (steps_seq trans h1 h2)⟩

/-! ## The overflow law on lists of runs -/

def midOutL (w : Nat) (r : List Nat) : List Nat := List.replicate w 2 ++ [1, 1] ++ tailF r

def firstOutL (w : Nat) (r : List Nat) : List Nat := [1, 1] ++ tailF (midOutL w r)

def sweepOutL : Nat → List Nat → List Nat → List Nat
  | w, [], r => firstOutL w r
  | w, v :: vs, r => sweepOutL v vs (midOutL w r)

/-- The runs after an overflow, from the block weights. -/
def ovfL : Nat → List Nat → List Nat
  | 0, [] => [1, 2, 1]
  | a + 1, [] => [1, 1] ++ tailF (List.replicate a 2 ++ [1, 1])
  | 0, [w] => [1, 1] ++ tailF (List.replicate w 2 ++ [1, 2, 1])
  | 0, w :: v :: vs => sweepOutL v vs (List.replicate w 2 ++ [1, 2, 1])
  | a + 1, w :: vs => sweepOutL w vs (List.replicate a 2 ++ [1, 1])

/-- The runs of the left-end visit after an overflow from runs 2 and 4. -/
def ovfF (x : List Nat) : List Nat := ovfL (ovfShape x (0, [])).1 (ovfShape x (0, [])).2

theorem rep_pairs (w : Nat) (T : Tape) : rep w [true, true, false] T = runsT (List.replicate w 2) T := by
  induction w with
  | zero => rfl
  | succ w ih => rw [rep_succ, ih]; rfl

theorem tailF_eq' (r : List Nat) : cons true (runsT r blank) = runsT (tailF r) blank := tailF_eq r

theorem midOut_eq (w : Nat) (r : List Nat) : midOut w (runs r) = runs (midOutL w r) := by
  unfold midOut midOutL runs
  rw [rep_pairs, runsT_append, runsT_append, ← tailF_eq']; rfl

theorem firstOut_eq (w : Nat) (r : List Nat) : firstOut w (runs r) = runs (firstOutL w r) := by
  unfold firstOut firstOutL
  rw [midOut_eq]; unfold runs; rw [runsT_append, ← tailF_eq']; rfl

theorem sweepOut_eq : ∀ (vs : List Nat) (w : Nat) (r : List Nat), sweepOut w vs (runs r) = runs (sweepOutL w vs r) := by
  intro vs
  induction vs with
  | nil => intro w r; exact firstOut_eq w r
  | cons v vs ih => intro w r; rw [sweepOut, midOut_eq, ih]; rfl

theorem runs_11 : cons true (cons false (cons true blank)) = runs [1, 1] := by
  show _ = cons true (cons false (cons true (cons false blank))); rw [cons_false_blank]

theorem runs_121 : cons true (cons false (cons true (cons true (cons false (cons true blank))))) = runs [1, 2, 1] := by
  show _ = cons true (cons false (cons true (cons true (cons false (cons true (cons false blank))))))
  rw [cons_false_blank]

theorem pre11 (l : List Nat) :
    cons true (cons false (cons true (cons false (cons true (runs l))))) = runs ([1, 1] ++ tailF l) := by
  unfold runs; rw [runsT_append, ← tailF_eq']; rfl

theorem ovfOut_eq (a : Nat) (ws : List Nat) : ovfOut a ws = runs (ovfL a ws) := by
  match a, ws with
  | 0, [] => exact runs_121
  | a + 1, [] =>
    show cons true (cons false (cons true (cons false (cons true (rep a [true, true, false]
      (cons true (cons false (cons true blank)))))))) = runs ([1, 1] ++ tailF (List.replicate a 2 ++ [1, 1]))
    rw [runs_11, rep_pairs, ← pre11]; unfold runs; rw [runsT_append]
  | 0, [w] =>
    show cons true (cons false (cons true (cons false (cons true (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank))))))))))) =
      runs ([1, 1] ++ tailF (List.replicate w 2 ++ [1, 2, 1]))
    rw [runs_121, rep_pairs, ← pre11]; unfold runs; rw [runsT_append]
  | 0, w :: v :: vs =>
    show sweepOut v vs (rep w [true, true, false]
      (cons true (cons false (cons true (cons true (cons false (cons true blank))))))) = _
    rw [runs_121, rep_pairs, show runsT (List.replicate w 2) (runs [1, 2, 1]) = runs (List.replicate w 2 ++ [1, 2, 1])
      by unfold runs; rw [runsT_append], sweepOut_eq]; rfl
  | a + 1, w :: vs =>
    show sweepOut w vs (rep a [true, true, false] (cons true (cons false (cons true blank)))) = _
    rw [runs_11, rep_pairs, show runsT (List.replicate a 2) (runs [1, 1]) = runs (List.replicate a 2 ++ [1, 1])
      by unfold runs; rw [runsT_append], sweepOut_eq]; rfl

/-- **The overflow law on runs.** From a left-end visit whose runs are all 2 or 4, the machine reaches the
left-end visit with the runs `ovfF x`. -/
theorem overflow_law_runs (x : List Nat) (h : ∀ r ∈ x, r = 2 ∨ r = 4) :
    ∃ n, steps (n + 1) (lv x) = some (lv (ovfF x)) := by
  obtain ⟨n, hn⟩ := overflow_law x h
  rw [ovfOut_eq] at hn
  exact ⟨n, hn⟩

end H99198
