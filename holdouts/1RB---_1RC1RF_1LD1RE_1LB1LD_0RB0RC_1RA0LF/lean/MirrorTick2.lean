import MirrorClock

/-!
# The second-regime tick of 1LB---_1LC1LF_1RD1LE_1RB1RD_0LB0LC_1LA0RF (mirror image of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF)

When the zeros left of the block run out, the block has `1 1` beside it (the second regime of the machine's README).
Then a tick is: the sweep `rule_sweep2` (written by `bbtools.symtm.prove`; it moves the `1 1` four cells left and
leaves `0^(4n+10)` behind), one P-step, and the ordinary ticks `0, ..., n` of `tick` (`MirrorClock.lean`), which eat
the `4n+4` zeros between the `1 1` and the block.

**Theorem `tick2`.**  For every level `n`, if `W` reaches `W'` by `2^(n+1)` P-steps of total cost `E`, then

    L 0 0 0 0 1 1 E> 1^(6+4n) 0 W   reaches   L 1 1 E> 1^(6+4n+4) 0 W'   in exactly  E + 56·2^n − 4  steps,

for every `L`.  So in the second regime the block still grows by 4 per tick, the `1 1` moves 4 cells away from it
into the zeros beyond, and the word goes through `2^(n+1)` applications of P.
-/

namespace H98843M

open TM

/-- The second-regime sweep: `0 0 0 0 1 1 E> 1^(6+4n) 0` becomes `1 1 0^(4n+10) F> 0`. -/
theorem rule_sweep2 (n : Nat) (L R : Tape) :
    steps (4 * n + 28) ⟨cons true (cons true (cons false (cons false (cons false (cons false (L)))))), cons true (cons true (cons true (cons true (cons true (cons true (rep (4 * n) [true] (cons false (R)))))))), .E⟩ = some ⟨rep (4 * n) [false] (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (L))))))))))))), cons false (R), .F⟩ := by
  have h0 : steps 28 ⟨cons true (cons true (cons false (cons false (cons false (cons false (L)))))), cons true (cons true (cons true (cons true (cons true (cons true (rep (4 * n) [true] (cons false (R)))))))), .E⟩ = some ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (L)))))))))))), rep (4 * n) [true] (cons false (R)), .F⟩ := rfl
  have c1 : ∀ L R : Tape, steps 1 ⟨app [] L, app [true] R, .F⟩ = some ⟨app [] (app [false] L), R, .F⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 1) ⟨(L), rep n [true] R, .F⟩ = some ⟨(rep n [false] L), R, .F⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((4 * n) * 1) ⟨cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (L)))))))))))), rep (4 * n) [true] (cons false (R)), .F⟩ = some ⟨rep (4 * n) [false] (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (L))))))))))))), cons false (R), .F⟩ :=
    g1 (4 * n) (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (L))))))))))))) (cons false (R))
  exact steps_congr trans (a := 28 + ((4 * n) * 1)) (by omega) (steps_seq trans h0 (h1))

/-- **The second-regime tick**, for every level `n`. -/
theorem tick2 (n : Nat) (W W' : Tape) (E : Nat) (h : PChain (2 ^ (n + 1)) W W' E) (L : Tape) :
    steps (E + 56 * 2 ^ n - 4) ⟨cons true (cons true (cons false (cons false (cons false (cons false L))))), J n W, .E⟩ =
      some ⟨cons true (cons true L), J (n + 1) W', .E⟩ := by
  have hn := NP_eq (n + 1) 0
  have hc := CS_eq (n + 1) 0
  simp only [Nat.pow_zero, Nat.zero_add] at hn hc
  rw [show 2 ^ (n + 1) = 1 + NP 0 (n + 1) by omega] at h
  obtain ⟨W1, E1, E2, h1, h2, he⟩ := PChain.split _ _ h
  cases h1 with
  | succ hs hz =>
    cases hz
    -- the sweep
    have s0 := rule_sweep2 n L W
    -- the P-step
    have s1 := hs (rep (4 * n) [false] (cons false (cons false (cons false (cons false (cons true (cons true L)))))))
    -- ticks 0 .. n
    have s2 := chain (n + 1) 0 (fun i _ _ => tick i) W1 W' E2 h2 (cons true (cons true L))
    have z : rep (4 * (n + 1)) [false] (cons true (cons true L)) =
        cons false (cons false (cons false (cons false (rep (4 * n) [false] (cons true (cons true L)))))) := by
      rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]; rfl
    rw [z, show 0 + (n + 1) = n + 1 by omega] at s2
    simp only [zeros_cons] at s0 s1
    have := steps_seq trans s0 (steps_seq trans s1 s2)
    refine steps_congr trans ?_ this
    have p : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have p5 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [p] at hc
    generalize 2 ^ n = q at *
    omega

end H98843M
