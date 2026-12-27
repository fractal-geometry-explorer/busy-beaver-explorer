import Walls

/-!
# The whole machine as seven moves, for 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD

Look at the head only in two situations:

* `goL L R` : it has just moved left in state E onto the first cell of `L`;
* `goR L R` : it is in state D on the first cell of `R`.

(`L` is read from the head to the left, `R` to the right.)  From either, the next cells fix what happens:

| | before | after |
|---|---|---|
| `L1` | `goL (0 L) R` | `goR (1 L) R` |
| `L2` | `goL (1 0 L) R` | `goL L (1 0 R)` |
| `L3` | `goL (1 1 c L) R` | `goR L (c 0 0 R)` |
| `R1` | `goR L (1 0 R)` | `goR (1 0 L) R` |
| `R2` | `goR L (0 1 R)` | `goR (0 1 L) R` |
| `R3` | `goR L (1 1 R)` | `goL L (1 0 R)` |
| `R4` | `goR L (0 0 0 R)` | `goL L (1 0 1 R)` |
| `R5` | `goR (1^j 0 1 c L) (0 0 1 R)` | `goR L (c 1^(j+5) R)` |
| halt | `goR (1^j 0 0 L) (0 0 1 R)` | |

`macro_total`: the list is complete, so the machine halts exactly when it reaches the last row.
`no_halt_of_any_left`: the run from blank tape reaches `goR L blank`.  So if no left tape `L` leads from there to a halt,
the machine never halts.  That "if" is observed, not proved.
The other theorems put the moves together into the turns on the list of gaps between walls.
-/

namespace H180739

open TM

/-- The head has just moved left in state E onto the first cell of `L`. -/
abbrev goL (L R : Tape) : Config := enter .E L R
/-- The head is in state D on the first cell of `R`. -/
abbrev goR (L R : Tape) : Config := leave .D L R

/-- `j` ones. -/
def ones (j : Nat) (T : Tape) : Tape := rep j [true] T

theorem ones_succ (j : Nat) (T : Tape) : ones (j + 1) T = cons true (ones j T) := rfl

theorem ones_push (j : Nat) (T : Tape) : ones j (cons true T) = cons true (ones j T) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ones_succ, ih, ones_succ]

/-! ## The seven moves -/

theorem L1 (L R : Tape) : Runs (goL (cons false L) R) (goR (cons true L) R) := ⟨1, rfl⟩
theorem L2 (L R : Tape) : Runs (goL (app [true, false] L) R) (goL L (app [true, false] R)) := ⟨2, rfl⟩
theorem L3 (c : Bool) (L R : Tape) :
    Runs (goL (app [true, true, c] L) R) (goR L (app [c, false, false] R)) := ⟨2, rfl⟩
theorem R1 (L R : Tape) : Runs (goR L (app [true, false] R)) (goR (app [true, false] L) R) := ⟨2, rfl⟩
theorem R2 (L R : Tape) : Runs (goR L (app [false, true] R)) (goR (app [false, true] L) R) := ⟨2, rfl⟩
theorem R3 (L R : Tape) : Runs (goR L (app [true, true] R)) (goL L (app [true, false] R)) := ⟨3, rfl⟩
theorem R4 (L R : Tape) :
    Runs (goR L (app [false, false, false] R)) (goL L (app [true, false, true] R)) := ⟨7, rfl⟩

/-- State B goes left over ones and stops on the first 0. -/
theorem back_ones (j : Nat) (L R : Tape) :
    Runs (enter .B (ones j (cons false L)) R) (enter .B (cons false L) (ones j R)) := by
  induction j generalizing R with
  | zero => exact .refl _
  | succ j ih =>
    have h : Runs (enter .B (cons true (ones j (cons false L))) R)
        (enter .B (ones j (cons false L)) (cons true R)) := ⟨1, rfl⟩
    have h' := h.trans (ih (cons true R))
    rwa [ones_push] at h'

theorem to_back (L R : Tape) :
    Runs (goR L (app [false, false, true] R)) (enter .B L (app [true, true, true] R)) := ⟨5, rfl⟩

theorem ones_three (j : Nat) (R : Tape) : ones j (app [true, true, true] R) = ones (j + 3) R := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ones_succ, ih, Nat.add_right_comm j 1 3, ones_succ (j + 3)]

theorem R5 (j : Nat) (c : Bool) (L R : Tape) :
    Runs (goR (ones j (app [false, true, c] L)) (app [false, false, true] R)) (goR L (cons c (ones (j + 5) R))) := by
  have h := (to_back _ R).trans (back_ones j (app [true, c] L) (app [true, true, true] R))
  rw [ones_three] at h
  exact h.trans ⟨2, rfl⟩

theorem halts_at (j : Nat) (L R : Tape) :
    ∃ n c, steps n (goR (ones j (app [false, false] L)) (app [false, false, true] R)) = some c ∧ step c = none := by
  obtain ⟨n, h⟩ := (to_back _ R).trans (back_ones j (cons false L) (app [true, true, true] R))
  exact ⟨n + 1, _, steps_seq _ h rfl, rfl⟩

/-! ## The list is complete -/

/-- The halting situation. -/
def Stops (c : Config) : Prop :=
  ∃ j L R, c = goR (ones j (app [false, false] L)) (app [false, false, true] R)

/-- From some cell on there are only 0s. -/
def Fin (T : Tape) : Prop := ∃ N, ∀ n, N ≤ n → T n = false

/-- One of the two situations, with finitely many 1s on the tape. -/
def Seen (c : Config) : Prop := ∃ L R, Fin L ∧ Fin R ∧ (c = goL L R ∨ c = goR L R)

theorem fin_cons {a : Bool} {T : Tape} : Fin (cons a T) ↔ Fin T := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun n hn => h (n + 1) (by omega)⟩
  · rintro ⟨N, h⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h m (by omega)

theorem fin_app {w : List Bool} {T : Tape} : Fin (app w T) ↔ Fin T := by
  induction w with
  | nil => exact Iff.rfl
  | cons a w ih => exact fin_cons.trans ih

theorem fin_ones {j : Nat} {T : Tape} : Fin (ones j T) ↔ Fin T := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => rw [ones_succ]; exact fin_cons.trans ih

theorem split1 (T : Tape) : ∃ a S, T = cons a S := ⟨T 0, tail T, by funext n; cases n <;> rfl⟩

theorem split_ones (T : Tape) (h : ∃ n, T n = false) : ∃ j S, T = ones j (cons false S) := by
  obtain ⟨n, h⟩ := h
  induction n generalizing T with
  | zero =>
    obtain ⟨a, S, rfl⟩ := split1 T
    have : a = false := h
    subst this
    exact ⟨0, S, rfl⟩
  | succ n ih =>
    obtain ⟨a, S, rfl⟩ := split1 T
    cases a with
    | false => exact ⟨0, S, rfl⟩
    | true =>
      obtain ⟨j, S', rfl⟩ := ih S h
      exact ⟨j + 1, S', rfl⟩

/-- At least one step from `c` to `c'`. -/
def Goes (c c' : Config) : Prop := ∃ n, steps (n + 1) c = some c'

theorem Runs.goes {a b : Config} (h : Runs a b) (hne : a ≠ b) : Goes a b := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => exact absurd (Option.some.inj h) hne
  | succ n => exact ⟨n, h⟩

/-- **The seven moves and the halt are all there is**: from either situation the machine halts, or it comes, after at least one step, to one of the two
situations again. -/
theorem macro_total (c : Config) (hc : Seen c) : Stops c ∨ ∃ c', Seen c' ∧ Goes c c' := by
  obtain ⟨L, R, hL, hR, rfl | rfl⟩ := hc
  · refine .inr ?_
    obtain ⟨a, L, rfl⟩ := split1 L
    obtain ⟨b, L, rfl⟩ := split1 L
    obtain ⟨d, L, rfl⟩ := split1 L
    simp only [fin_cons] at hL
    cases a
    · exact ⟨goR (cons true (cons b (cons d L))) R, ⟨_, _, by simpa only [fin_cons], hR, .inr rfl⟩, 0, rfl⟩
    cases b
    · exact ⟨goL (cons d L) (app [true, false] R), ⟨_, _, by simpa only [fin_cons], fin_app.2 hR, .inl rfl⟩, 1, rfl⟩
    · exact ⟨goR L (app [d, false, false] R), ⟨_, _, hL, fin_app.2 hR, .inr rfl⟩, 1, rfl⟩
  · obtain ⟨a, R, rfl⟩ := split1 R
    obtain ⟨b, R, rfl⟩ := split1 R
    obtain ⟨d, R, rfl⟩ := split1 R
    simp only [fin_cons] at hR
    cases a <;> cases b
    · cases d
      · exact .inr ⟨goL L (app [true, false, true] R), ⟨_, _, hL, fin_app.2 hR, .inl rfl⟩, 6, rfl⟩
      · obtain ⟨j, S, rfl⟩ := split_ones L (by obtain ⟨N, h⟩ := hL; exact ⟨N, h N (Nat.le_refl _)⟩)
        obtain ⟨e, S, rfl⟩ := split1 S
        obtain ⟨f, S, rfl⟩ := split1 S
        simp only [fin_ones, fin_cons] at hL
        cases e
        · exact .inl ⟨j, cons f S, R, rfl⟩
        · refine .inr ⟨goR S (cons f (ones (j + 5) R)), ⟨_, _, hL, ?_, .inr rfl⟩, ?_⟩
          · exact fin_cons.2 (fin_ones.2 hR)
          · have h1 : steps 5 (goR (ones j (cons false (cons true (cons f S)))) (app [false, false, true] R)) =
                some (enter .B (ones j (cons false (cons true (cons f S)))) (app [true, true, true] R)) := rfl
            obtain ⟨n, h2⟩ := back_ones j (cons true (cons f S)) (app [true, true, true] R)
            rw [ones_three] at h2
            have h3 : steps 2 (enter .B (cons false (cons true (cons f S))) (ones (j + 3) R)) =
                some (goR S (cons f (ones (j + 5) R))) := rfl
            have h := steps_seq _ (steps_seq _ h1 h2) h3
            exact ⟨5 + n + 1, h⟩
    · exact .inr ⟨goR (app [false, true] L) (cons d R), ⟨_, _, fin_app.2 hL, fin_cons.2 hR, .inr rfl⟩, 1, rfl⟩
    · exact .inr ⟨goR (app [true, false] L) (cons d R), ⟨_, _, fin_app.2 hL, fin_cons.2 hR, .inr rfl⟩, 1, rfl⟩
    · exact .inr ⟨goL L (app [true, false] (cons d R)), ⟨_, _, hL, fin_app.2 (fin_cons.2 hR), .inl rfl⟩, 2, rfl⟩

theorem steps_after {a b : Nat} {c c' c'' : Config} (h₁ : steps a c = some c') (h₂ : steps (a + b) c = some c'') :
    steps b c' = some c'' := by
  induction a generalizing c with
  | zero =>
    obtain rfl := Option.some.inj h₁
    simpa using h₂
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e] at h₂
    cases hs : step c with
    | none => simp [steps, TM.steps, hs] at h₁
    | some d =>
      exact ih ((steps_succ_of_step trans a hs).symm.trans h₁) ((steps_succ_of_step trans (a + b) hs).symm.trans h₂)

/-- **What is left to prove.**  The run from blank tape reaches state D at the right end of the tape after 7 steps.  So if no left tape leads from
there to a halt, the machine never halts. -/
theorem no_halt_of_any_left (h : ∀ L, Fin L → ¬ TM.Halts trans (goR L blank)) : ¬ HaltsFromBlank := by
  rintro ⟨n, c, hn, hc⟩
  have h7 : steps 7 init = some (goR (app [true, false, false, true] blank) blank) := by
    refine congrArg some ?_
    refine Cfg.mk.injEq .. |>.mpr ⟨?_, ?_, rfl⟩
    · funext n; rcases n with _ | _ | _ | _ | n <;> rfl
    · funext n; cases n <;> rfl
  have hF : Fin (app [true, false, false, true] blank) := fin_app.2 ⟨0, fun _ _ => rfl⟩
  refine h _ hF ?_
  by_cases hle : 7 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + m := ⟨n - 7, by omega⟩
    refine ⟨m, c, ?_, hc⟩
    exact steps_after h7 hn
  · exfalso
    obtain ⟨b, hb⟩ : ∃ b, 7 = n + (b + 1) := ⟨6 - n, by omega⟩
    rw [hb] at h7
    cases (steps_halt trans hn hc b).symm.trans h7

/-! ## Turns on the list of gaps -/

/-- Going left over a row of `10`. -/
theorem left_row (n : Nat) (L R : Tape) :
    Runs (goL (rep n [true, false] L) R) (goL L (rep n [true, false] R)) := by
  induction n generalizing R with
  | zero => exact .refl _
  | succ n ih =>
    have h := (L2 (rep n [true, false] L) R).trans (ih _)
    rwa [rep_app_comm] at h

/-- Going right over a row of `10`. -/
theorem right_row (n : Nat) (L R : Tape) :
    Runs (goR L (rep n [true, false] R)) (goR (rep n [true, false] L) R) := by
  induction n generalizing L with
  | zero => exact .refl _
  | succ n ih =>
    have h := (R1 L (rep n [true, false] R)).trans (ih _)
    rwa [rep_app_comm] at h

/-- An even gap up to a wall `11`, and the next gap is 2 or more: the head turns there, and the next gap loses its first cell. -/
theorem even_gap (n : Nat) (L R : Tape) :
    Runs (goL (rep n [true, false] (app [true, true, false] L)) R) (goL L (app [true, false, true] (rep n [true, false] R))) :=
  ((left_row n _ R).trans (L3 false L _)).trans (R4 L _)

/-- The same, but the next gap is 1: the head turns right instead. -/
theorem even_gap_one (n : Nat) (L R : Tape) :
    Runs (goL (rep n [true, false] (app [true, true, true] L)) R)
      (goR (app [true, false] L) (cons false (rep n [true, false] R))) :=
  ((left_row n _ R).trans (L3 true L _)).trans (R1 L _)

/-- An odd gap up to a wall `00`: the head turns right and crosses the gap again. -/
theorem odd_gap (n : Nat) (L R : Tape) :
    Runs (goL (rep n [true, false] (cons false L)) R) (goR (rep n [true, false] (cons true L)) R) :=
  ((left_row n _ R).trans (L1 L _)).trans (right_row n _ R)

/-- One round of the loop at short gaps: 28 steps move the pair `01` from the right to the left. -/
theorem loop_once (L R : Tape) :
    Runs (goL (app [true, true, true, true] L) (app [true, false, true, false] (app [false, true] R)))
      (goL (app [true, true, true, true] (app [false, true] L)) (app [true, false, true, false] R)) := ⟨28, rfl⟩

/-- The loop: it shortens the gap on the right by 2 each round, for as long as there are pairs `01`. -/
theorem loop (n : Nat) (L R : Tape) :
    Runs (goL (app [true, true, true, true] L) (app [true, false, true, false] (rep n [false, true] R)))
      (goL (app [true, true, true, true] (rep n [false, true] L)) (app [true, false, true, false] R)) := by
  induction n generalizing L with
  | zero => exact .refl _
  | succ n ih =>
    have h := (loop_once L (rep n [false, true] R)).trans (ih _)
    rwa [rep_app_comm] at h

end H180739

#print axioms H180739.macro_total
#print axioms H180739.halts_at
#print axioms H180739.no_halt_of_any_left
#print axioms H180739.even_gap
#print axioms H180739.loop
