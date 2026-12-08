import Machine
import TM.ListFrame

/-!
# The round law for tapes of any length (7 December 2026)

Generated one-block lemmas (`py/roundlaw.py`, by `tools/py/bbtools/symtm.py`) and, by hand, the induction over the
list of runs.

A *left-end visit* is the head in state E on the blank cell left of the tape, the tape being runs of ones
separated by single 0s: `lv x` for the list of run lengths `x` (all at least 1).  One *round* is the run from one
left-end visit to the next.  `round_law`: if the list has an odd run, the round reaches the left-end visit
`lv (2 :: y)` with `y = scanF x`, for every list `x` of any length:

* every even run `2j+2` before the first odd run becomes the runs `1, ..., 1 (j times), 2`
  (cells `1^(2j+2) 0` become `(10)^j 110`);
* the first odd run `2k+1` becomes `k` runs of 1, and its last 1 joins the next run (`s` becomes `s+1`; if there is
  no next run, a run of 1 is left);
* everything after is unchanged, and a new pair `110` appears at the left end (the leading 2).

So the machine never halts inside a round.  If every run is even, the head leaves the right end of the tape
(`overflow_start`): that is the only place where a halt can come from.
-/

namespace H99198

open TM

/-- fwd -/
theorem fwd_one_raw (j : Nat) (L R : Tape) :
    steps (4 * j + 5) ⟨L, cons true (cons true (rep (j) [true, true] (cons false (R)))), .C⟩ = some ⟨cons true (cons true (rep (j) [false, true] (cons true (L)))), R, .C⟩ := by
  have h0 : steps 1 ⟨L, cons true (cons true (rep (j) [true, true] (cons false (R)))), .C⟩ = some ⟨cons true (L), cons true (rep (j) [true, true] (cons false (R))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons true (L), cons true (rep (j) [true, true] (cons false (R))), .D⟩ = some ⟨cons true (L), rep (j) [true, true] (cons true (cons false (R))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (j) [true, true] (cons false (R))) = rep (j) [true, true] (cons true (cons false (R))) from
      rep_rotate (j) [true] [true, true] [true, true] rfl (cons false (R))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ := fun _ _ => rfl
  have h2 : steps ((j) * 4) ⟨cons true (L), rep (j) [true, true] (cons true (cons false (R))), .D⟩ = some ⟨rep (j) [false, true] (cons true (L)), cons true (cons false (R)), .D⟩ :=
    cross_r trans c2 (j) (cons true (L)) (cons true (cons false (R)))
  have h3 : steps 4 ⟨rep (j) [false, true] (cons true (L)), cons true (cons false (R)), .D⟩ = some ⟨cons true (cons true (rep (j) [false, true] (cons true (L)))), R, .C⟩ := rfl
  exact steps_congr trans (a := 1 + (0 + ((j) * 4 + (4)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- ret0 -/
theorem ret_zero_raw (L R : Tape) :
    steps (3) ⟨cons true (cons true (cons true (L))), cons true (R), .E⟩ = some ⟨L, cons true (cons true (cons true (cons false (R)))), .E⟩ := by
  have h0 : steps 3 ⟨cons true (cons true (cons true (L))), cons true (R), .E⟩ = some ⟨L, cons true (cons true (cons true (cons false (R)))), .E⟩ := rfl
  exact steps_congr trans (a := 3) (by omega) (h0)

/-- retS -/
theorem ret_succ_raw (j : Nat) (L R : Tape) :
    steps (2 * j + 5) ⟨cons true (cons true (cons false (cons true (rep (j) [false, true] (cons true (L)))))), cons true (R), .E⟩ = some ⟨L, cons true (cons true (cons false (rep (j) [true, false] (cons true (cons true (cons false (R))))))), .E⟩ := by
  have h0 : steps 3 ⟨cons true (cons true (cons false (cons true (rep (j) [false, true] (cons true (L)))))), cons true (R), .E⟩ = some ⟨cons true (rep (j) [false, true] (cons true (L))), cons false (cons true (cons true (cons false (R)))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (j) [false, true] (cons true (L))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨rep (j) [true, false] (cons true (cons true (L))), cons false (cons true (cons true (cons false (R)))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (j) [false, true] (cons true (L))) = rep (j) [true, false] (cons true (cons true (L))) from
      rep_rotate (j) [true] [false, true] [true, false] rfl (cons true (L))]
  have c2 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [true, false] R), .E⟩ := fun _ _ => rfl
  have h2 : steps ((j) * 2) ⟨rep (j) [true, false] (cons true (cons true (L))), cons false (cons true (cons true (cons false (R)))), .E⟩ = some ⟨cons true (cons true (L)), cons false (rep (j) [true, false] (cons true (cons true (cons false (R))))), .E⟩ :=
    cross_l trans c2 (j) (cons true (cons true (L))) (cons true (cons true (cons false (R))))
  have h3 : steps 2 ⟨cons true (cons true (L)), cons false (rep (j) [true, false] (cons true (cons true (cons false (R))))), .E⟩ = some ⟨L, cons true (cons true (cons false (rep (j) [true, false] (cons true (cons true (cons false (R))))))), .E⟩ := rfl
  exact steps_congr trans (a := 3 + (0 + ((j) * 2 + (2)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- stop1 -/
theorem stop_one_raw (L R : Tape) :
    steps (2) ⟨L, cons true (cons false (R)), .C⟩ = some ⟨L, cons true (cons true (R)), .E⟩ := by
  have h0 : steps 2 ⟨L, cons true (cons false (R)), .C⟩ = some ⟨L, cons true (cons true (R)), .E⟩ := rfl
  exact steps_congr trans (a := 2) (by omega) (h0)

/-- stopodd -/
theorem stop_odd_raw (k : Nat) (L R : Tape) :
    steps (6 * k + 8) ⟨L, cons true (cons true (cons true (rep (k) [true, true] (cons false (R))))), .C⟩ = some ⟨L, cons true (cons true (cons false (rep (k) [true, false] (cons true (R))))), .E⟩ := by
  have h0 : steps 2 ⟨L, cons true (cons true (cons true (rep (k) [true, true] (cons false (R))))), .C⟩ = some ⟨cons false (cons true (L)), cons true (rep (k) [true, true] (cons false (R))), .E⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons true (L)), cons true (rep (k) [true, true] (cons false (R))), .E⟩ = some ⟨cons false (cons true (L)), rep (k) [true, true] (cons true (cons false (R))), .E⟩ := by
    simp only [steps_zero, show cons true (rep (k) [true, true] (cons false (R))) = rep (k) [true, true] (cons true (cons false (R))) from
      rep_rotate (k) [true] [true, true] [true, true] rfl (cons false (R))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [false] L, app [true, true] R, .E⟩ = some ⟨app [false] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have h2 : steps ((k) * 4) ⟨cons false (cons true (L)), rep (k) [true, true] (cons true (cons false (R))), .E⟩ = some ⟨cons false (rep (k) [false, true] (cons true (L))), cons true (cons false (R)), .E⟩ :=
    cross_r trans c2 (k) (cons true (L)) (cons true (cons false (R)))
  have h3 : steps 4 ⟨cons false (rep (k) [false, true] (cons true (L))), cons true (cons false (R)), .E⟩ = some ⟨cons true (rep (k) [false, true] (cons true (L))), cons false (cons true (R)), .E⟩ := rfl
  have h4 : steps 0 ⟨cons true (rep (k) [false, true] (cons true (L))), cons false (cons true (R)), .E⟩ = some ⟨rep (k) [true, false] (cons true (cons true (L))), cons false (cons true (R)), .E⟩ := by
    simp only [steps_zero, show cons true (rep (k) [false, true] (cons true (L))) = rep (k) [true, false] (cons true (cons true (L))) from
      rep_rotate (k) [true] [false, true] [true, false] rfl (cons true (L))]
  have c5 : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [true, false] R), .E⟩ := fun _ _ => rfl
  have h5 : steps ((k) * 2) ⟨rep (k) [true, false] (cons true (cons true (L))), cons false (cons true (R)), .E⟩ = some ⟨cons true (cons true (L)), cons false (rep (k) [true, false] (cons true (R))), .E⟩ :=
    cross_l trans c5 (k) (cons true (cons true (L))) (cons true (R))
  have h6 : steps 2 ⟨cons true (cons true (L)), cons false (rep (k) [true, false] (cons true (R))), .E⟩ = some ⟨L, cons true (cons true (cons false (rep (k) [true, false] (cons true (R))))), .E⟩ := rfl
  exact steps_congr trans (a := 2 + (0 + ((k) * 4 + (4 + (0 + ((k) * 2 + (2))))))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))


/-! ## The induction over the list of runs -/

/-- A run of `r` ones and the 0 after it, in front of `R`. -/
def run (r : Nat) (R : Tape) : Tape := rep r [true] (cons false R)

/-- The runs `x` in front of `T`. -/
def runsT : List Nat → Tape → Tape
  | [], T => T
  | r :: x, T => run r (runsT x T)

/-- The runs `x`, then blank tape. -/
def runs (x : List Nat) : Tape := runsT x blank

/-- The left-end visit with the runs `x`: state E on the blank cell left of the tape. -/
def lv (x : List Nat) : Config := ⟨blank, cons false (runs x), .E⟩

/-- What the first odd run leaves after its runs of 1: its last 1 joins the next run. -/
def tailF : List Nat → List Nat
  | [] => [1]
  | s :: rest => (s + 1) :: rest

/-- The scan of a round: `none` if every run is even (overflow), else the runs after the new leading pair. -/
def scanF : List Nat → Option (List Nat)
  | [] => none
  | r :: rest =>
    if r % 2 = 0 then (scanF rest).map (fun y => List.replicate ((r - 2) / 2) 1 ++ 2 :: y)
    else some (List.replicate (r / 2) 1 ++ tailF rest)

theorem rep_true_even (j : Nat) (X : Tape) :
    rep (2 * j + 2) [true] X = cons true (cons true (rep j [true, true] X)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 by omega, rep_succ, rep_succ, ih]; rfl

theorem rep_true_odd (k : Nat) (X : Tape) :
    rep (2 * k + 1) [true] X = cons true (rep k [true, true] X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, rep_succ, rep_succ, ih]; rfl

theorem runsT_append (a b : List Nat) (T : Tape) : runsT (a ++ b) T = runsT a (runsT b T) := by
  induction a with
  | nil => rfl
  | cons r a ih => simp only [List.cons_append, runsT, ih]

theorem rep_ones (k : Nat) (T : Tape) : rep k [true, false] T = runsT (List.replicate k 1) T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, ih]; rfl

theorem tailF_eq (rest : List Nat) : cons true (runs rest) = runs (tailF rest) := by
  cases rest with
  | nil => show cons true blank = cons true (cons false blank); rw [cons_false_blank]
  | cons s r => rfl

/-- The image of an even run `2j+2` on the left after the forward pass (cells `1 (10)^j 1 1`). -/
def evL (j : Nat) (L : Tape) : Tape := cons true (cons true (rep j [false, true] (cons true L)))

/-- What an even run `2j+2` becomes: `(10)^j 110`. -/
def hj (j : Nat) (R : Tape) : Tape := rep j [true, false] (cons true (cons true (cons false R)))

theorem ret_one (j : Nat) (L R : Tape) :
    ∃ n, steps n ⟨evL j L, cons true R, .E⟩ = some ⟨L, cons true (hj j R), .E⟩ := by
  cases j with
  | zero => exact ⟨_, ret_zero_raw L R⟩
  | succ j => exact ⟨_, ret_succ_raw j L R⟩

theorem hj_eq (j : Nat) (T : Tape) : hj j T = runsT (List.replicate j 1 ++ [2]) T := by
  rw [runsT_append, ← rep_ones]; rfl

/-- The forward pass and the return of a round, from state C at the first run, for every list of runs with an
odd run. -/
theorem scan_law : ∀ (x y : List Nat), (∀ r ∈ x, 0 < r) → scanF x = some y →
    ∀ L, ∃ n, steps n ⟨L, runs x, .C⟩ = some ⟨L, cons true (runs y), .E⟩ := by
  intro x
  induction x with
  | nil => intro y _ h; simp [scanF] at h
  | cons r rest ih =>
    intro y hpos hy L
    have hr : 0 < r := hpos r (by simp)
    have hrest : ∀ r ∈ rest, 0 < r := fun r' h' => hpos r' (by simp [h'])
    by_cases he : r % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, r = 2 * j + 2 := ⟨(r - 2) / 2, by omega⟩
      simp only [scanF, he, ite_true, Option.map_eq_some_iff] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      have hjj : (2 * j + 2 - 2) / 2 = j := by omega
      rw [hjj]
      have h1 := fwd_one_raw j L (runs rest)
      obtain ⟨n2, h2⟩ := ih y' hrest hy' (evL j L)
      obtain ⟨n3, h3⟩ := ret_one j L (runs y')
      have e : runs ((2 * j + 2) :: rest) = cons true (cons true (rep j [true, true] (cons false (runs rest)))) := by
        show rep (2 * j + 2) [true] (cons false (runs rest)) = _
        rw [rep_true_even]
      rw [e]
      have e2 : runs (List.replicate j 1 ++ 2 :: y') = hj j (runs y') := by
        rw [hj_eq]; show runsT (List.replicate j 1 ++ 2 :: y') blank = runsT (List.replicate j 1 ++ [2]) (runsT y' blank)
        rw [runsT_append, runsT_append]; rfl
      rw [e2]
      exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
      simp only [scanF, he, ite_false, Option.some.injEq] at hy
      subst hy
      have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk]
      cases k with
      | zero =>
        have h1 := stop_one_raw L (runs rest)
        rw [tailF_eq] at h1
        exact ⟨_, h1⟩
      | succ k =>
        have e : runs ((2 * (k + 1) + 1) :: rest) =
            cons true (cons true (cons true (rep k [true, true] (cons false (runs rest))))) := by
          show rep (2 * (k + 1) + 1) [true] (cons false (runs rest)) = _
          rw [rep_true_odd]; rfl
        rw [e]
        have h1 := stop_odd_raw k L (runs rest)
        have e2 : cons true (runs (List.replicate (k + 1) 1 ++ tailF rest)) =
            cons true (cons true (cons false (rep k [true, false] (cons true (runs rest))))) := by
          show cons true (runsT (List.replicate (k + 1) 1 ++ tailF rest) blank) = _
          rw [runsT_append, ← rep_ones, show runsT (tailF rest) blank = runs (tailF rest) from rfl, ← tailF_eq]
          rfl
        rw [e2]
        exact ⟨_, h1⟩

/-- **The round law.** From a left-end visit whose runs (all at least 1) include an odd run, the machine reaches
the left-end visit `lv (2 :: y)`, `y = scanF x`, without halting (in at least one step). -/
theorem round_law (x y : List Nat) (hpos : ∀ r ∈ x, 0 < r) (hy : scanF x = some y) :
    ∃ n, steps (n + 1) (lv x) = some (lv (2 :: y)) := by
  have h0 : steps 3 (lv x) = some ⟨cons true (cons true blank), runs x, .C⟩ := rfl
  obtain ⟨n1, h1⟩ := scan_law x y hpos hy (cons true (cons true blank))
  have h2 : steps 3 ⟨cons true (cons true blank), cons true (runs y), .E⟩ = some (lv (2 :: y)) := rfl
  exact ⟨n1 + 5, steps_congr trans (a := 3 + (n1 + 3)) (by omega) (steps_seq trans h0 (steps_seq trans h1 h2))⟩

/-- The left side after the forward pass over the runs `x` (all even), the first run nearest the head. -/
def imgL : List Nat → Tape → Tape
  | [], L => L
  | r :: x, L => imgL x (evL ((r - 2) / 2) L)

/-- **Overflow start.** If every run is even, the forward pass carries the head in state C past the right end of
the tape: the round leaves the tape instead of returning. -/
theorem overflow_start : ∀ (x : List Nat), (∀ r ∈ x, 0 < r ∧ r % 2 = 0) →
    ∀ L, ∃ n, steps n ⟨L, runs x, .C⟩ = some ⟨imgL x L, blank, .C⟩ := by
  intro x
  induction x with
  | nil => intro _ L; exact ⟨0, rfl⟩
  | cons r rest ih =>
    intro hpos L
    have hr := hpos r (by simp)
    have hrest : ∀ r ∈ rest, 0 < r ∧ r % 2 = 0 := fun r' h' => hpos r' (by simp [h'])
    obtain ⟨j, rfl⟩ : ∃ j, r = 2 * j + 2 := ⟨(r - 2) / 2, by omega⟩
    have hjj : (2 * j + 2 - 2) / 2 = j := by omega
    have e : runs ((2 * j + 2) :: rest) = cons true (cons true (rep j [true, true] (cons false (runs rest)))) := by
      show rep (2 * j + 2) [true] (cons false (runs rest)) = _
      rw [rep_true_even]
    rw [e]
    have h1 := fwd_one_raw j L (runs rest)
    obtain ⟨n2, h2⟩ := ih hrest (evL j L)
    have e3 : imgL ((2 * j + 2) :: rest) L = imgL rest (evL j L) := by simp only [imgL, hjj]
    rw [e3]
    exact ⟨_, steps_seq trans h1 h2⟩

/-- From a left-end visit whose runs are all even, the head reaches the blank right of the tape in state C. -/
theorem overflow_reached (x : List Nat) (hpos : ∀ r ∈ x, 0 < r ∧ r % 2 = 0) :
    ∃ n, steps (n + 1) (lv x) = some ⟨imgL x (cons true (cons true blank)), blank, .C⟩ := by
  have h0 : steps 3 (lv x) = some ⟨cons true (cons true blank), runs x, .C⟩ := rfl
  obtain ⟨n1, h1⟩ := overflow_start x hpos (cons true (cons true blank))
  exact ⟨n1 + 2, steps_congr trans (a := 3 + n1) (by omega) (steps_seq trans h0 h1)⟩

end H99198
