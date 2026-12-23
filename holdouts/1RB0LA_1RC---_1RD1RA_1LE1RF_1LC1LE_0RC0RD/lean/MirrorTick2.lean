import MirrorClock

/-!
# The second-regime tick of 1LB0RA_1LC---_1LD1LA_1RE1LF_1RC1RE_0LC0LD (mirror image of 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD)

When the zeros left of the block run out, the block has `1 1` beside it (the second regime: the phase-map orbit of
`holdouts/R02-clock-word/py/cwmodel.py` then goes through tick starts `1 1 0^(4n+4) D> J 0 W`).  A tick there is the
sweep `rule_sweep2` (the `1 1` becomes the `1 0 0 0` below a counter of n+1 zero digits), the counter `cnt (n+1)`
of `MirrorClock.lean`, and the finish `rule_fin2` (the `1 1` comes back, four cells further out).  The two rules are
written by `bbtools.symtm.prove`.

**Theorem `tick2`.**  For every level `n`, if `W` reaches `W'` by `2^(n+1)` P-steps of total cost `E`, then

    L 0 0 0 0 1 1 D> 1^(5+4n) 0 W   reaches   L 1 1 D> 1^(9+4n) 0 W'   in exactly  E + 102·2^n − 4  steps,

for every `L`.
-/

namespace H44966M

open TM

/-- The second-regime sweep: `0 0 0 0 1 1 D> 1^(5+4n) 0` becomes the counter at zero with `1 0 0 0` below it, `1 0 0 0 (0000)^(n+1) 1 1 1 1 E>`. -/
theorem rule_sweep2 (n : Nat) (L R : Tape) :
    steps (4 * n + 36) ⟨cons true (cons true (cons false (cons false (cons false (cons false (L)))))), cons true (cons true (cons true (cons true (cons true (rep (n) [true, true, true, true] (cons false (R))))))), .D⟩ = some ⟨cons true (cons true (cons true (cons true (rep (n) [false, false, false, false] (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L))))))))))))), R, .E⟩ := by
  have h0 : steps 26 ⟨cons true (cons true (cons false (cons false (cons false (cons false (L)))))), cons true (cons true (cons true (cons true (cons true (rep (n) [true, true, true, true] (cons false (R))))))), .D⟩ = some ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L)))))))), cons true (cons true (cons true (rep (n) [true, true, true, true] (cons false (R))))), .A⟩ := rfl
  have h1 : steps 0 ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L)))))))), cons true (cons true (cons true (rep (n) [true, true, true, true] (cons false (R))))), .A⟩ = some ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L)))))))), rep (n) [true, true, true, true] (cons true (cons true (cons true (cons false (R))))), .A⟩ := by
    simp only [steps_zero, show cons true (cons true (cons true (rep (n) [true, true, true, true] (cons false (R))))) = rep (n) [true, true, true, true] (cons true (cons true (cons true (cons false (R))))) from
      rep_rotate (n) [true, true, true] [true, true, true, true] [true, true, true, true] rfl (cons false (R))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, true, true, true] R, .A⟩ = some ⟨app [] (app [false, false, false, false] L), R, .A⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨(L), rep n [true, true, true, true] R, .A⟩ = some ⟨(rep n [false, false, false, false] L), R, .A⟩ := fun n => cross_r trans c2 n
  have h2 : steps ((n) * 4) ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L)))))))), rep (n) [true, true, true, true] (cons true (cons true (cons true (cons false (R))))), .A⟩ = some ⟨rep (n) [false, false, false, false] (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L))))))))), cons true (cons true (cons true (cons false (R)))), .A⟩ :=
    g2 (n) (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L))))))))) (cons true (cons true (cons true (cons false (R)))))
  have h3 : steps 10 ⟨rep (n) [false, false, false, false] (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L))))))))), cons true (cons true (cons true (cons false (R)))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (rep (n) [false, false, false, false] (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (L))))))))))))), R, .E⟩ := rfl
  exact steps_congr trans (a := 26 + (0 + ((n) * 4 + (10)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- The second-regime finish: back from the last excursion with the counter full, `1 0 0 0 (1000)^(n+1) 1 1 1 F> 1` becomes `1 1 D> 1^(9+4n) 0`. -/
theorem rule_fin2 (n : Nat) (L R : Tape) :
    steps (14 * n + 29) ⟨cons true (cons true (cons true (rep (n) [false, false, false, true] (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))))), cons true (R), .F⟩ = some ⟨cons true (cons true (L)), cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (rep (n) [true, true, true, true] (cons true (cons false (R))))))))))), .D⟩ := by
  have h0 : steps 2 ⟨cons true (cons true (cons true (rep (n) [false, false, false, true] (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))))), cons true (R), .F⟩ = some ⟨cons true (rep (n) [false, false, false, true] (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))), cons true (cons true (cons false (R))), .F⟩ := rfl
  have h1 : steps 0 ⟨cons true (rep (n) [false, false, false, true] (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))), cons true (cons true (cons false (R))), .F⟩ = some ⟨rep (n) [true, false, false, false] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))), cons true (cons true (cons false (R))), .F⟩ := by
    simp only [steps_zero, show cons true (rep (n) [false, false, false, true] (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))) = rep (n) [true, false, false, false] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))) from
      rep_rotate (n) [true] [false, false, false, true] [true, false, false, false] rfl (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))]
  have c2 : ∀ L R : Tape, steps 14 ⟨app [true, false, false, false] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [true, true, true, true] R), .F⟩ := fun _ _ => rfl
  have g2 : ∀ (n : Nat) (L R : Tape), steps (n * 14) ⟨rep n [true, false, false, false] L, (cons true (R)), .F⟩ = some ⟨L, (cons true (rep n [true, true, true, true] R)), .F⟩ := fun n => cross_l trans c2 n
  have h2 : steps ((n) * 14) ⟨rep (n) [true, false, false, false] (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))), cons true (cons true (cons false (R))), .F⟩ = some ⟨cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L))))))))), cons true (rep (n) [true, true, true, true] (cons true (cons false (R)))), .F⟩ :=
    g2 (n) (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L)))))))))) (cons true (cons false (R)))
  have h3 : steps 27 ⟨cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false (cons true (L))))))))), cons true (rep (n) [true, true, true, true] (cons true (cons false (R)))), .F⟩ = some ⟨cons true (cons true (L)), cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (rep (n) [true, true, true, true] (cons true (cons false (R))))))))))), .D⟩ := rfl
  exact steps_congr trans (a := 2 + (0 + ((n) * 14 + (27)))) (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))


/-- **The second-regime tick**, for every level `n`. -/
theorem tick2 (n : Nat) (W W' : Tape) (E : Nat) (h : PChain (2 ^ (n + 1)) W W' E) (L : Tape) :
    steps (E + 102 * 2 ^ n - 4) ⟨cons true (cons true (cons false (cons false (cons false (cons false L))))), J n W, .D⟩ =
      some ⟨cons true (cons true L), J (n + 1) W', .D⟩ := by
  have s0 := rule_sweep2 n L W
  have e0 : rep n [false, false, false, false] (cons false (cons false (cons false (cons false
      (cons false (cons false (cons false (cons true L)))))))) =
      rep (n + 1) [false, false, false, false] (cons false (cons false (cons false (cons true L)))) :=
    rep_app_comm n _ _
  rw [e0] at s0
  have s1 := cnt (n + 1) W W' E h (cons false (cons false (cons false (cons true L))))
  have e1 : rep (n + 1) [false, false, false, true] (cons false (cons false (cons false (cons true L)))) =
      rep n [false, false, false, true] (cons false (cons false (cons false (cons true
        (cons false (cons false (cons false (cons true L)))))))) :=
    (rep_app_comm n _ _).symm
  rw [e1] at s1
  have s2 := rule_fin2 n L W'
  rw [o4_cons] at s2
  have e3 : cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true
      (rep n [true, true, true, true] (cons false W')))))))))) = J (n + 1) W' := by
    unfold J; rw [rep_succ]; rfl
  rw [e3] at s2
  have := steps_seq trans s0 (steps_seq trans s1 s2)
  refine steps_congr trans ?_ this
  have q := IC_eq (n + 1)
  have p : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  have p5 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [p] at q
  generalize 2 ^ n = q at *
  omega

end H44966M
