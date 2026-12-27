"""Generate lean/Boundary.lean: the rarer rebuild starts of 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---, those that the
copy, drain, nesting and fuel = gap + 1 theorems leave out: a nesting with two movers on the right, fuel that ends
three pairs past an odd gap, and the fuel-0 starts that follow it.

usage: python3 py/gen_boundary.py lean/Boundary.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.symtm import prove  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

m = Machine.parse('1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---')
SEGS = [
    ('merge_res_gen', 'R 0 0 1 1 0 0 1 0 0 1 1 1 0 (01)^a+2 E> 0 X', 'R E> 0 0 1 0 1 1 (01)^a+6 X'),
    ('botq_gen', '0^inf 1 0 (01)^a+2 E> 0 X', '0^inf 1 0 1 0 (10)^a+2 D> X'),
    ('botrun_gen', '0^inf 1 (01)^a+1 E> 0 X', '0^inf 1 0 0 1 1 0 0 (10)^a D> X'),
    ('frozen1100_gen', 'R 0 0 1 1 0 0 1 0 0 1 1 1 (01)^a+2 E> 0 X', 'R 0 0 1 1 0 0 1 0 0 1 0 1 0 (10)^a+2 D> X'),
    ('frozen1_m1_gen', 'R 0 0 1 1 0 0 1 1 0 (01)^a+2 E> 0 X', 'R 0 0 0 1 0 1 0 1 0 0 1 1 0 0 (10)^a D> X'),
    ('restart_any_even_gen', 'Z 0 1 0 0 1 1 0 0 1 0 (01)^a+2 E> 0^inf', 'Z 0 (01)^3 0 0 1 1 0 (01)^a+5 E> 0^inf'),
]

PULL = r'''  have pull : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
'''

BODY = r'''
/-- Q's walk over an even gap `2j + 2` and the restart, whatever lies below the gap's mover after one pair: a
transfer starts in S0 on no pairs with fuel `4j + 7`. -/
theorem tail_any_even (j : Nat) (T : Tape) :
    ∃ s, steps s (Q1 (2 * j + 2) 2 (w0 (rep 1 [true, false] T))) = some (Cfgm false 0 3 [4 * j + 7] T) := by
  have h1 := bounce1 (2 * j + 1) 1 (w0 (rep 1 [true, false] T))
  have h2 := walk j 1 3 (w0 (rep 1 [true, false] T))
  rw [show 1 + 2 * j = 2 * j + 1 by omega, show 3 + 1 + 4 * j = 4 * j + 2 + 2 by omega] at h2
  have h3 := restart_any_even_gen (4 * j + 2) T
PULL  simp only [Cfgm, Q0, movers, mv, w0, rep_succ, rep_zero, app_cons, app_nil, pull] at h2 h3 ⊢
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **The fuel-0 start, gap at least one pair**: the empty fuel mover goes (`bounce_f0`), Q and its run freeze (a
`1`, run `A + 4`), and Q walks on the next mover: a nesting with no fuel. -/
theorem nest_head_zero (A x n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 1) (A + 1) (0 :: (n + 2) :: rest) L) =
      some (Q1 (n + 2) 2 (w0 (movers rest (rep (A + 4) [true, false] (cons true (rep x [true, false] L)))))) :=
  bounce_f0 false 13 A (fun c L R => qr0_cells A c L R) x n rest hr L

/-- **The fuel-0 start on no pairs** (Q against the left block's mover): `turnA_gen` turns Q and its run into a
mover `a + 2` above `1 1 1 0 0`, and Q walks on the next mover. -/
theorem nest_head_zero0 (a n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false 0 (a + 2) (0 :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (mv (a + 2) (cons true (cons true (cons true (cons false (cons false L))))))))) := by
  have hA := turnA_gen a L
  obtain ⟨s, h⟩ := bounceY_f0 _ _ _ (fun R => hA R) n rest hr
  rw [afterA] at h
  exact ⟨_, h⟩

/-- **Fuel three pairs past an odd gap**: `M[2k+1, x+1 ..] 0 (a+2) M[2k+4, n+2, rest]` is `copy_odd` with the fuel
running out on the last bounce (`turnE_gen` in `bounceY_f1`): the next transfer starts on `x` with fuel 0, the
new gap `a + 6k + 9` at the far end of the right block. -/
theorem copy_odd_f3 (k n x a : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (a + 2) ((2 * k + 4) :: (n + 2) :: rest) (w0 (mv (x + 1) Z)))
      = some (Cfgm false x 3 (0 :: (n + 2) :: (rest ++ [a + 6 * k + 9])) (w0 Z)) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 1 (a + 1) 2 ((n + 2) :: rest) hr' (w0 (mv (x + 1) Z))
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show 2 + 2 * k + 2 = 2 * k + 4 by omega,
    show a + 1 + 1 + 6 * k = (a + 1 + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (a + 1 + 6 * k) 0 2 ((n + 2) :: rest) hr' (w0 (mv (x + 1) Z))
  rw [show a + 1 + 6 * k + 4 = (a + 2 + 6 * k) + 3 by omega] at h2
  have hC := turnC_gen (a + 2 + 6 * k) (mv (x + 1) Z)
  have h3 := bounce_gen _ _ _ true (fun R => hC R) 1 ((n + 2) :: rest) hr'
  have hD := turnD_gen (a + 2 + 6 * k) (mv (x + 1) Z)
  have h4 := bounce_gen _ _ _ true (fun R => hD R) 0 ((n + 2) :: rest) hr'
  rw [afterD] at h4
  have e4 : movers ((0 + 1) :: (n + 2) :: rest) (mv (a + 2 + 6 * k + 7) (cons true (mv (x + 1) Z)))
      = movers (1 :: (n + 2) :: (rest ++ [a + 6 * k + 9])) (cons true (mv (x + 1) Z)) := by
    simp only [movers, movers_append, show a + 2 + 6 * k + 7 = a + 6 * k + 9 by omega]
  rw [e4] at h4
  have hE := turnE_gen x Z
  obtain ⟨s5, h5⟩ := bounceY_f1 _ _ _ (fun R => hE R) n (rest ++ [a + 6 * k + 9]) (gaps_ok rest hr _ (by omega))
  unfold Cfgm at h1 h2 ⊢
  simp only [rep_zero] at h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5)))⟩

/-- **Nesting with two movers on the right, odd last mover** (`nest_head_even`, then `tail_any_odd`): Q walks
over `2j + 3` and the new transfer starts on the frozen run itself (S1, fuel `4j + 6`); un-nesting follows. -/
theorem nest2_even_odd (A k x j : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 3) (A + 1) [2 * k + 2, 2 * j + 3] L) =
      some (Cfgm false (A + 6 * k + 10) 4 [4 * j + 6] (cons true (rep x [true, false] L))) := by
  obtain ⟨s1, h1⟩ := nest_head_even A k x (2 * j + 1) [] (by simp) L
  obtain ⟨s2, h2⟩ := tail_any_odd j (rep (A + 6 * k + 10) [true, false] (cons true (rep x [true, false] L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- As `nest2_even_odd`, odd fuel (`nest_head_odd`). -/
theorem nest2_odd_odd (A k x j : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 4) (A + 1) [2 * k + 3, 2 * j + 3] L) =
      some (Cfgm false (A + 6 * k + 13) 4 [4 * j + 6] (cons false (rep x [true, false] L))) := by
  obtain ⟨s1, h1⟩ := nest_head_odd A k x (2 * j + 1) [] (by simp) L
  obtain ⟨s2, h2⟩ := tail_any_odd j (rep (A + 6 * k + 13) [true, false] (cons false (rep x [true, false] L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- As `nest2_even_odd`, fuel one pair (`nest_head_one`). -/
theorem nest2_one_odd (A x j : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2) (A + 1) [1, 2 * j + 3] L) =
      some (Cfgm false (A + 7) 4 [4 * j + 6] (cons false (rep x [true, false] L))) := by
  obtain ⟨s1, h1⟩ := nest_head_one A x (2 * j + 1) [] (by simp) L
  obtain ⟨s2, h2⟩ := tail_any_odd j (rep (A + 7) [true, false] (cons false (rep x [true, false] L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Nesting with two movers on the right, even last mover** (`nest_head_even`, then `tail_any_even`): the new
transfer starts in S0 on the frozen run, one pair taken (fuel `4j + 7`). -/
theorem nest2_even_even (A k x j : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 3) (A + 1) [2 * k + 2, 2 * j + 2] L) =
      some (Cfgm false (A + 6 * k + 9) 3 [4 * j + 7] (cons true (rep x [true, false] L))) := by
  obtain ⟨s1, h1⟩ := nest_head_even A k x (2 * j) [] (by simp) L
  obtain ⟨s2, h2⟩ := tail_any_even j (rep (A + 6 * k + 9) [true, false] (cons true (rep x [true, false] L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- As `nest2_even_even`, odd fuel. -/
theorem nest2_odd_even (A k x j : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 4) (A + 1) [2 * k + 3, 2 * j + 2] L) =
      some (Cfgm false (A + 6 * k + 12) 3 [4 * j + 7] (cons false (rep x [true, false] L))) := by
  obtain ⟨s1, h1⟩ := nest_head_odd A k x (2 * j) [] (by simp) L
  obtain ⟨s2, h2⟩ := tail_any_even j (rep (A + 6 * k + 12) [true, false] (cons false (rep x [true, false] L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- As `nest2_even_even`, fuel one pair. -/
theorem nest2_one_even (A x j : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2) (A + 1) [1, 2 * j + 2] L) =
      some (Cfgm false (A + 6) 3 [4 * j + 7] (cons false (rep x [true, false] L))) := by
  obtain ⟨s1, h1⟩ := nest_head_one A x (2 * j) [] (by simp) L
  obtain ⟨s2, h2⟩ := tail_any_even j (rep (A + 6) [true, false] (cons false (rep x [true, false] L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Fuel three pairs past an odd gap, then the fuel-0 nesting** (`copy_odd_f3`, `nest_head_zero`,
`nest_tail_odd`): `M[2k+1, x+2 ..] 0 (a+2) M[2k+4, 2j+3, g+1, rest]` becomes the transfer
`M[g+1, rest .. a+6k+9] 0 4 M[4j+6]` above the frozen `1 6 M[x ..]`. -/
theorem f3_zero_odd (k x a j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (a + 2) ((2 * k + 4) :: (2 * j + 3) :: (g + 1) :: rest) (w0 (mv (x + 2) Z)))
      = some (Cfgm false (g + 1) 4 [4 * j + 6]
          (w0 (movers (rest ++ [a + 6 * k + 9]) (rep 6 [true, false] (cons true (rep x [true, false] (w0 Z))))))) := by
  have hr1 : ∀ y ∈ (g + 1) :: rest, 1 ≤ y := by
    intro y hy; simp at hy; rcases hy with rfl | hy
    · omega
    · exact hr y hy
  obtain ⟨s1, h1⟩ := copy_odd_f3 k (2 * j + 1) (x + 1) a ((g + 1) :: rest) hr1 Z
  have hr2 : ∀ y ∈ (g + 1) :: (rest ++ [a + 6 * k + 9]), 1 ≤ y := gaps_ok ((g + 1) :: rest) hr1 _ (by omega)
  obtain ⟨s2, h2⟩ := nest_head_zero 2 x (2 * j + 1) ((g + 1) :: (rest ++ [a + 6 * k + 9])) hr2 (w0 Z)
  obtain ⟨s3, h3⟩ := nest_tail_odd j g (movers (rest ++ [a + 6 * k + 9]) (rep 6 [true, false] (cons true (rep x [true, false] (w0 Z)))))
  simp only [List.cons_append] at h1
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **The same with no pairs left below** (`x = 0`, as at bounce 586 on the reservoir): `nest_head_zero0` turns Q
and its run into a mover `3` above `1 1 1 0 0`, and Q walks on `2j + 3`. -/
theorem f3_zero0_odd (k a j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (a + 2) ((2 * k + 4) :: (2 * j + 3) :: (g + 1) :: rest) (w0 (mv 1 Z)))
      = some (Cfgm false (g + 1) 4 [4 * j + 6]
          (w0 (movers (rest ++ [a + 6 * k + 9]) (mv 3 (cons true (cons true (cons true (cons false (cons false Z))))))))) := by
  have hr1 : ∀ y ∈ (g + 1) :: rest, 1 ≤ y := by
    intro y hy; simp at hy; rcases hy with rfl | hy
    · omega
    · exact hr y hy
  obtain ⟨s1, h1⟩ := copy_odd_f3 k (2 * j + 1) 0 a ((g + 1) :: rest) hr1 Z
  have hr2 : ∀ y ∈ (g + 1) :: (rest ++ [a + 6 * k + 9]), 1 ≤ y := gaps_ok ((g + 1) :: rest) hr1 _ (by omega)
  obtain ⟨s2, h2⟩ := nest_head_zero0 1 (2 * j + 1) ((g + 1) :: (rest ++ [a + 6 * k + 9])) hr2 Z
  obtain ⟨s3, h3⟩ := nest_tail_odd j g (movers (rest ++ [a + 6 * k + 9]) (mv 3 (cons true (cons true (cons true (cons false (cons false Z)))))))
  simp only [List.cons_append] at h1
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **The copy of an even gap with a `1` right below its mover** (`copy_even` with `rep (x+1) [true, false] Y`
replaced by `cons true Y`, as on the reservoir at bounces 479, 5,159 and 1,283,667): the next transfer starts on
the `1` with no pairs (S1). -/
theorem copy_even_bit (k n a : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k) (a + 2) ((n + 2 * k + 3) :: rest) (w0 (cons true Y)))
      = some (Cfgm false 0 4 ((n + 1) :: (rest ++ [a + 6 * k + 2])) (cons true Y)) := by
  have h1 := walkm k 0 (a + 1) (n + 1) rest hr (w0 (cons true Y))
  rw [show 0 + 2 * k = 2 * k by omega, show n + 1 + 2 * k + 2 = n + 2 * k + 3 by omega,
    show a + 1 + 1 + 6 * k = (a + 6 * k) + 2 by omega, show n + 1 + 2 = (n + 1) + 2 by omega] at h1
  have hA := turnA_gen (a + 6 * k) (cons true Y)
  have h2 := bounce_gen _ _ _ true (fun R => hA R) (n + 1) rest hr
  rw [afterA] at h2
  have hB := turnB_gen (cons true Y)
  have h3 := bounce_gen _ _ _ true (fun R => hB R) n (rest ++ [a + 6 * k + 2]) (gaps_ok rest hr _ (by omega))
  have e2 : movers ((n + 1 + 1) :: rest) (mv (a + 6 * k + 2) (cons true (cons true (cons true (cons false (cons false (cons true Y)))))))
      = movers ((n + 2) :: (rest ++ [a + 6 * k + 2])) (cons true (cons true (cons true (cons false (cons false (cons true Y)))))) := by
    simp only [movers, movers_append]
  rw [e2] at h2
  unfold Cfgm at h1 ⊢
  simp only [rep_zero] at h1
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **Fuel two pairs past an even gap** (bounce 107,180): `copy_even_any` with the fuel ending on its last bounce
(`turnB_gen` in `bounceY_f1`): the next transfer starts on `x + 1` with fuel 0, and nests at once
(`nest_head_zero`). -/
theorem copy_even_f2 (k n x a : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k) (a + 2) ((2 * k + 2) :: (n + 2) :: rest) (w0 (rep (x + 1) [true, false] Y)))
      = some (Cfgm false (x + 1) 4 (0 :: (n + 2) :: (rest ++ [a + 6 * k + 2])) Y) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 0 (a + 1) 0 ((n + 2) :: rest) hr' (w0 (rep (x + 1) [true, false] Y))
  rw [show 0 + 2 * k + 2 = 2 * k + 2 by omega, show 0 + 2 * k = 2 * k by omega,
    show a + 1 + 1 + 6 * k = (a + 6 * k) + 2 by omega] at h1
  have hA := turnA_gen (a + 6 * k) (rep (x + 1) [true, false] Y)
  have h2 := bounce_gen _ _ _ true (fun R => hA R) 0 ((n + 2) :: rest) hr'
  rw [afterA] at h2
  have e2 : movers ((0 + 1) :: (n + 2) :: rest) (mv (a + 6 * k + 2) (cons true (cons true (cons true (cons false (cons false (rep (x + 1) [true, false] Y)))))))
      = movers (1 :: (n + 2) :: (rest ++ [a + 6 * k + 2])) (cons true (cons true (cons true (cons false (cons false (rep (x + 1) [true, false] Y)))))) := by
    simp only [movers, movers_append]
  rw [e2] at h2
  have hB := turnB_gen (rep (x + 1) [true, false] Y)
  obtain ⟨s3, h3⟩ := bounceY_f1 _ _ _ (fun R => hB R) n (rest ++ [a + 6 * k + 2]) (gaps_ok rest hr _ (by omega))
  unfold Cfgm at h1 ⊢
  simp only [rep_zero] at h1
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **A frozen `1` on a one-pair mover** (the reservoir, bounce 491): one bounce (`frozen1_m1_gen`) makes Q and its
run a gap `a + 2` at the far end of the right block, and the `1` and the one-pair mover become a frozen `0`: the
next transfer starts on it with no pairs (S0). -/
theorem unnest_res1 (a n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (R : Tape) :
    ∃ s, steps s (Cfgm false 0 (a + 2) ((n + 2) :: rest) (cons true (mv 1 R))) =
      some (Cfgm false 0 3 ((n + 1) :: (rest ++ [a + 2])) (cons false R)) := by
  have hT := frozen1_m1_gen a R
  have h := bounce_gen _ _ _ true (fun X => hT X) n rest hr
  have pull : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
  have e : cons true (cons false (cons true (rep a [false, true] (cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false (R))))))))))))))))))
      = mv (a + 2) (rep 3 [true, false] (cons false (cons false R))) := by
    rw [rot1]
    simp only [mv, pull, rep_succ, rep_zero, app_cons, app_nil]
  rw [e] at h
  have e2 : movers ((n + 1) :: rest) (mv (a + 2) (rep 3 [true, false] (cons false (cons false R))))
      = movers ((n + 1) :: (rest ++ [a + 2])) (rep 3 [true, false] (cons false (cons false R))) := by
    simp only [movers, movers_append]
  rw [e2] at h
  unfold Cfgm
  simp only [rep_zero]
  exact ⟨_, h⟩

/-- **An odd gap above `1 1 0 0` on a one-pair mover** (the reservoir, bounce 1,281,327; what `nest_head_zero0`
leaves): `walkm` and `bounce0m` bring Q (long form) against the `1 1 0 0`, and one bounce (`frozen1100_gen`) clears
it: Q, in its short form, has the one-pair mover's pair on its left. -/
theorem frozen_1100 (k A n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (R : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (A + 1) ((n + 2 * k + 3) :: rest)
        (cons true (cons true (cons false (cons false (mv 1 R)))))) =
      some (Cfgm false 1 (A + 6 * k + 8) ((n + 1) :: rest) (w0 R)) := by
  have h1 := walkm k 1 A (n + 1) rest hr (cons true (cons true (cons false (cons false (mv 1 R)))))
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show n + 1 + 2 * k + 2 = n + 2 * k + 3 by omega,
    show A + 1 + 6 * k = (A + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k) 0 (n + 1) rest hr (cons true (cons true (cons false (cons false (mv 1 R)))))
  rw [show A + 6 * k + 4 = (A + 6 * k + 2) + 2 by omega] at h2
  have hT := frozen1100_gen (A + 6 * k + 2) R
  have h3 := bounce_gen _ _ _ true (fun X => hT X) n rest hr
  have pull : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
  have e : cons true (cons false (cons true (rep (A + 6 * k + 2 + 2) [false, true] (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons false (cons true (cons true (cons false (cons false (R))))))))))))))))) = rep (A + 6 * k + 8) [true, false] (cons false (rep 1 [true, false] (w0 R))) := by
    rw [rot1]
    simp only [w0, pull, rep_succ, rep_zero, app_cons, app_nil]
  rw [e] at h3
  unfold Cfgm at h1 h2 ⊢
  simp only [rep_zero] at h1 h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **A transfer start right on the left end** `0^inf 1` (bounce 1,283,669, when the reservoir is used up): one
bounce (`botq_gen`) makes Q and its run a run of `a + 5` pairs on the `1`, and the next (`botrun_gen`) makes that run
a mover `a + 6` at the bottom of the block: the tape is one block, a one-block moment (`bottom_odd`,
`bottom_even`). -/
theorem bot_start (a n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ s, steps s (Cfgm false 0 (a + 2) ((n + 3) :: rest) Bot) =
      some ⟨movers ((n + 1) :: (rest ++ [a + 6])) Bot, blank, .E⟩ := by
  have hT := botq_gen a
  have h1 := bounce_gen _ _ _ true (fun X => hT X) (n + 1) rest hr
  have pull : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
  have e1 : cons true (cons false (cons true (rep (a + 2) [false, true] (cons false (cons true (cons false (cons true blank)))))))
      = rep (a + 5) [true, false] (cons true blank) := by
    rw [rot1]
    simp only [pull, rep_succ, rep_zero, app_cons, app_nil]
  rw [e1] at h1
  have hR := botrun_gen (a + 4)
  have h2 := bounce_gen _ _ _ true (fun X => hR X) n rest hr
  have e2 : cons true (cons false (cons true (rep (a + 4) [false, true] (cons false (cons false (cons true (cons true (cons false (cons false (cons true blank)))))))))) = mv (a + 6) (cons true blank) := by
    rw [rot1]
    simp only [mv, pull, rep_succ, rep_zero, app_cons, app_nil]
  rw [e2] at h2
  have e3 : movers ((n + 1) :: rest) (mv (a + 6) (cons true blank)) = movers ((n + 1) :: (rest ++ [a + 6])) (cons true blank) := by
    simp only [movers, movers_append]
  rw [e3] at h2
  unfold Cfgm Bot
  simp only [rep_zero]
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **The `1 1 1 0 0` above the reservoir merges into it** (bounce 5,163): with Q on no pairs above `1 1 1 0 0` and a
one-pair mover, the left sweep goes on through (`merge_res_gen`: they read as one swept mover `a + 6`), through the
reservoir to the left end, and the bounce ends as a one-block bounce (`res_turn_gen`): the tape is one block. -/
theorem merge_res (a n : Nat) (rest os : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (hos : ∀ g ∈ os, 1 ≤ g) :
    ∃ s, steps s (Cfgm false 0 (a + 2) ((n + 2) :: rest)
        (cons true (cons true (cons true (cons false (cons false (mv 1 (movers os Bot)))))))) =
      some ⟨movers ((n + 1) :: (rest ++ [a + 6] ++ os ++ [1])) Bot, blank, .E⟩ := by
  unfold Bot
  have hg : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := left_all ((n + 2) :: rest) hg
    (rep (a + 2) [true, false] (cons false (cons true (cons true (cons true (cons false (cons false (mv 1 (movers os (cons true blank)))))))))) blank
  rw [cons_false_blank] at h1
  have h2 := merge_res_gen a (movers os (cons true blank)) (swL ((n + 2) :: rest).reverse blank)
  have h3 := left_all os hos (cons true blank) (W (a + 6) (swL ((n + 2) :: rest).reverse blank))
  have h4 := res_turn_gen (swL os.reverse (W (a + 6) (swL ((n + 2) :: rest).reverse blank)))
  have hp : ∀ g ∈ os.reverse ++ [a + 6] ++ rest.reverse, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with hg | rfl | hg
    · exact hos g hg
    · omega
    · exact hr g hg
  have e : swL os.reverse (W (a + 6) (swL ((n + 2) :: rest).reverse blank))
      = swL ((os.reverse ++ [a + 6] ++ rest.reverse) ++ [n + 2]) blank := by
    simp only [List.reverse_cons, swL_append, swL]
  have hA := steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))
  rw [e] at hA
  have hR := (right_gen (os.reverse ++ [a + 6] ++ rest.reverse) hp n blank
    (cons true (cons true (cons false (cons false (cons true blank)))))).2
  have h5 : ∀ Z : Tape, steps 1 ⟨cons false (mv n Z), blank, .D⟩ = some ⟨mv (n + 1) Z, blank, .E⟩ := fun _ => rfl
  have h := steps_seq trans hA (steps_seq trans hR (h5 _))
  have e2 : mv (n + 1) (movers (os.reverse ++ [a + 6] ++ rest.reverse).reverse
      (cons true (cons false (cons false (cons true (cons true (cons false (cons false (cons true blank)))))))))
      = movers ((n + 1) :: (rest ++ [a + 6] ++ os ++ [1])) (cons true blank) := by
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.singleton_append, List.cons_append, movers, movers_append]
    rfl
  rw [e2] at h
  unfold Cfgm
  simp only [rep_zero]
  exact ⟨_, h⟩

end H71372
'''.replace('PULL', PULL)


def main(path):
    gens = [prove(m, nm, s, e, count_first=True)[0] for nm, s, e in SEGS]
    text = """import FuelGap

/-!
# The rebuild's rarer starts

Generated by `py/gen_boundary.py` (`python3 py/gen_boundary.py lean/Boundary.lean`); do not edit by hand.

Of the 21,913 transfer starts that `block_sim.py rule 1.3e6` meets to 1.88·10^12 steps, matched cell by cell
against the theorems' left tapes (`py/cover.py`), 11 fall outside the copy, drain, nesting, un-nesting and
fuel = gap + 1 theorems. This file covers all 11:

* a nesting with only two movers on the right (bounces 17 and 30,359): Q walks over the last mover and the new
  transfer starts on the frozen run itself (`tail_any_odd`, `tail_any_even` with `restart_any_even_gen`);
  `nest2_{even,odd,one}_{odd,even}`;
* fuel three pairs past an odd gap (bounce 586) or two past an even one (bounce 107,180): the copy with the fuel
  ending on its last bounce (`copy_odd_f3`, `copy_even_f2`), then a start with fuel 0, which nests at once
  (`nest_head_zero`, or `nest_head_zero0` when the gap is used up, as on the reservoir); `f3_zero_odd`,
  `f3_zero0_odd`;
* on the reservoir: the copy of an even gap with a `1` right below its mover (`copy_even_bit`; bounces 479, 5,159,
  1,283,667), a frozen `1` on a one-pair mover (`unnest_res1`, bounce 491), and an odd gap above the `1 1 0 0` that
  `nest_head_zero0` leaves (`frozen_1100`, bounce 1,281,327).

* the two starts where the tape merges into one block at the left end: above `1 1 1 0 0` and a one-pair mover on
  the reservoir (`merge_res`, bounce 5,163), and right on `0^inf 1` (`bot_start`, bounce 1,283,669).
-/

set_option linter.unusedSimpArgs false

namespace H71372
open TM

""" + '\n'.join(gens) + BODY
    with open(path, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main(sys.argv[1])
