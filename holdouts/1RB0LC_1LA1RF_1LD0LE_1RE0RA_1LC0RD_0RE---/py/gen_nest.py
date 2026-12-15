"""Generate lean/Nest.lean: the rebuild's nesting, in 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---.

When the fuel of a transfer runs out inside the gap and the right block has more movers, the fuel mover shrinks to
no pairs (`bounce_f1`), one more bounce (`bounce_f0`) turns the next mover of the right block into the background
of Q's walk, Q walks over it (`bounce1`, `walk`), and one bounce (`restart_odd_gen`, `restart_even_gen`) starts a
new transfer one level up, on the right block's next mover, while the old transfer stays frozen below it.

usage: python3 py/gen_nest.py lean/Nest.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.symtm import prove  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

m = Machine.parse('1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---')
SEGS = [
    ('lm0_gen', 'L 0 0 1 1 0 E> 0 R', 'L E> 0 0 1 0 1 1 R'),
    ('end1_gen', 'X 0 0 1 1 0 (01)^n 0 D> 0 1 0 1 1 0 1 0^inf', 'X 0 0 1 1 0 (01)^n+2 0 0 1 1 0 E> 0^inf'),
    ('end0_gen', 'X 0 0 1 1 0 (01)^n 0 D> 0 1 0 1 1 0^inf', 'X 0 0 1 1 0 (01)^n+2 1 (01)^2 E> 0^inf'),
    ('restart_odd_gen', 'X 0 0 1 1 0 (01)^g 0 0 1 1 0 0 (01)^a+4 E> 0^inf',
     'X 0 0 1 1 0 (01)^g 0 (01)^4 0 0 1 1 0 (01)^a+2 E> 0^inf'),
    ('restart_even_gen', 'X 0 0 1 1 0 (01)^g+1 0 0 1 1 0 0 1 0 (01)^a+2 E> 0^inf',
     'X 0 0 1 1 0 (01)^g 0 (01)^3 0 0 1 1 0 (01)^a+5 E> 0^inf'),
]

BODY = r'''
/-- The left sweep over a mover with no pairs left: as `lm`, in 15 steps. -/
theorem lm0 (L R : Tape) : steps 15 ⟨mv 0 L, cons false R, .E⟩ = some ⟨L, cons false (W 0 R), .E⟩ :=
  lm0_gen L R

/-- **The bounce that empties the fuel.** As `bounce_m`, with the fuel mover at one pair and another mover behind
it: the fuel mover is left with no pairs (`end1_gen` at the right end). -/
theorem bounce_f1 (q : Bool) (base a : Nat) (hq : ∀ (c : Nat) (L R : Tape),
      steps (4 * a + base) ⟨rep (a + 1) [true, false] (cons q (rep (c + 1) [true, false] L)), cons false R, .E⟩ =
        some ⟨rep (a + 1) [false, true] (cons false (cons true (cons false (cons (!q) (rep c [true, false] L))))),
          R, .D⟩)
    (c n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm q (c + 1) (a + 1) (1 :: (n + 2) :: rest) L) =
      some (Cfgm (!q) c (a + 4) (0 :: (n + 2) :: rest) L) := by
  have hg : ∀ g ∈ 1 :: (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | rfl | hg
    · omega
    · omega
    · exact hr g hg
  have h1 := left_all (1 :: (n + 2) :: rest) hg (rep (a + 1) [true, false] (cons q (rep (c + 1) [true, false] L))) blank
  have h2 := hq c L (swL (1 :: (n + 2) :: rest).reverse blank)
  have hp : ∀ g ∈ rest.reverse, 1 ≤ g := fun g hg' => hr g (List.mem_reverse.mp hg')
  have h3 := right_all rest.reverse hp n
    (rep (a + 1) [false, true] (cons false (cons true (cons false (cons (!q) (rep c [true, false] L)))))) (swL [1] blank)
  rw [List.reverse_reverse, rebracket (a + 1) (!q) (rep c [true, false] L), show a + 1 + 3 = a + 4 by omega] at h3
  have h4 := end1_gen n (movers rest (rep (a + 4) [true, false] (cons (!q) (rep c [true, false] L))))
  have hrev : (1 :: (n + 2) :: rest).reverse = (rest.reverse ++ [n + 2]) ++ [1] := by simp
  rw [hrev, swL_append] at h1 h2
  rw [cons_false_blank] at h1
  unfold Cfgm
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

/-- **The bounce that ends a level.** With the fuel mover at no pairs, one more bounce turns Q and the run into a
frozen transfer and the next mover of the right block, gap `n + 2`, into the background of Q's walk (`end0_gen`). -/
theorem bounce_f0 (q : Bool) (base a : Nat) (hq : ∀ (c : Nat) (L R : Tape),
      steps (4 * a + base) ⟨rep (a + 1) [true, false] (cons q (rep (c + 1) [true, false] L)), cons false R, .E⟩ =
        some ⟨rep (a + 1) [false, true] (cons false (cons true (cons false (cons (!q) (rep c [true, false] L))))),
          R, .D⟩)
    (c n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm q (c + 1) (a + 1) (0 :: (n + 2) :: rest) L) =
      some (Q1 (n + 2) 2 (w0 (movers rest (rep (a + 4) [true, false] (cons (!q) (rep c [true, false] L)))))) := by
  have hg : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h0 := lm0 (movers ((n + 2) :: rest) (rep (a + 1) [true, false] (cons q (rep (c + 1) [true, false] L)))) blank
  have h1 := left_all ((n + 2) :: rest) hg (rep (a + 1) [true, false] (cons q (rep (c + 1) [true, false] L))) (W 0 blank)
  have h2 := hq c L (swL ((n + 2) :: rest).reverse (W 0 blank))
  have hp : ∀ g ∈ rest.reverse, 1 ≤ g := fun g hg' => hr g (List.mem_reverse.mp hg')
  have h3 := right_all rest.reverse hp n
    (rep (a + 1) [false, true] (cons false (cons true (cons false (cons (!q) (rep c [true, false] L)))))) (W 0 blank)
  rw [List.reverse_reverse, rebracket (a + 1) (!q) (rep c [true, false] L), show a + 1 + 3 = a + 4 by omega] at h3
  have h4 := end0_gen n (movers rest (rep (a + 4) [true, false] (cons (!q) (rep c [true, false] L))))
  have hrev : ((n + 2) :: rest).reverse = rest.reverse ++ [n + 2] := by simp
  rw [hrev] at h1 h2
  rw [cons_false_blank] at h0
  unfold Cfgm Q1
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))⟩

/-- The start of the fuel's last two bounces, even fuel `2k + 2`: `walkm`, `bounce0m`, `bounce_f1`, `bounce_f0`.
Q and its run are frozen (`1`, run `n0 + 3f + 3`, gap `x` left of it) and Q walks on the next mover, gap `n + 2`. -/
theorem nest_head_even (A k x n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 3) (A + 1) ((2 * k + 2) :: (n + 2) :: rest) L) =
      some (Q1 (n + 2) 2 (w0 (movers rest (rep (A + 6 * k + 10) [true, false] (cons true (rep x [true, false] L)))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k (x + 3) A 0 ((n + 2) :: rest) hr' L
  rw [show x + 3 + 2 * k = x + 2 * k + 3 by omega, show 0 + 2 * k + 2 = 2 * k + 2 by omega,
    show A + 1 + 6 * k = A + 6 * k + 1 by omega, show 0 + 2 = 2 by omega] at h1
  have h2 := bounce0m (A + 6 * k) (x + 2) 0 ((n + 2) :: rest) hr' L
  rw [show x + 2 + 1 = x + 3 by omega, show 0 + 2 = 2 by omega, show A + 6 * k + 4 = A + 6 * k + 3 + 1 by omega,
    show x + 2 = x + 1 + 1 by omega, show 0 + 1 = 1 by omega] at h2
  obtain ⟨s3, h3⟩ := bounce_f1 true 9 (A + 6 * k + 3) (fun c L R => qr1_cells (A + 6 * k + 3) c L R) (x + 1) n rest hr L
  rw [show A + 6 * k + 3 + 4 = A + 6 * k + 6 + 1 by omega] at h3
  obtain ⟨s4, h4⟩ := bounce_f0 false 13 (A + 6 * k + 6) (fun c L R => qr0_cells (A + 6 * k + 6) c L R) x n rest hr L
  rw [show A + 6 * k + 6 + 4 = A + 6 * k + 10 by omega] at h4
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

/-- As `nest_head_even`, odd fuel `2k + 3`: `walkm`, `bounce0m`, `bounce1m`, `bounce_f1`, `bounce_f0`; Q is frozen
as a `0`. -/
theorem nest_head_odd (A k x n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 4) (A + 1) ((2 * k + 3) :: (n + 2) :: rest) L) =
      some (Q1 (n + 2) 2 (w0 (movers rest (rep (A + 6 * k + 13) [true, false] (cons false (rep x [true, false] L)))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k (x + 4) A 1 ((n + 2) :: rest) hr' L
  rw [show x + 4 + 2 * k = x + 2 * k + 4 by omega, show 1 + 2 * k + 2 = 2 * k + 3 by omega,
    show A + 1 + 6 * k = A + 6 * k + 1 by omega, show 1 + 2 = 3 by omega] at h1
  have h2 := bounce0m (A + 6 * k) (x + 3) 1 ((n + 2) :: rest) hr' L
  rw [show x + 3 + 1 = x + 4 by omega, show 1 + 2 = 3 by omega, show A + 6 * k + 4 = A + 6 * k + 3 + 1 by omega,
    show x + 3 = x + 2 + 1 by omega, show 1 + 1 = 0 + 2 by omega] at h2
  have h3 := bounce1m (A + 6 * k + 3) (x + 2) 0 ((n + 2) :: rest) hr' L
  rw [show A + 6 * k + 3 + 4 = A + 6 * k + 6 + 1 by omega, show x + 2 = x + 1 + 1 by omega,
    show 0 + 1 = 1 by omega] at h3
  obtain ⟨s4, h4⟩ := bounce_f1 false 13 (A + 6 * k + 6) (fun c L R => qr0_cells (A + 6 * k + 6) c L R) (x + 1) n rest hr L
  rw [show A + 6 * k + 6 + 4 = A + 6 * k + 9 + 1 by omega] at h4
  obtain ⟨s5, h5⟩ := bounce_f0 true 9 (A + 6 * k + 9) (fun c L R => qr1_cells (A + 6 * k + 9) c L R) x n rest hr L
  rw [show A + 6 * k + 9 + 4 = A + 6 * k + 13 by omega] at h5
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5)))⟩

/-- As `nest_head_odd` for fuel 1 (the case `k = -1`): `bounce_f1` and `bounce_f0` only. -/
theorem nest_head_one (A x n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2) (A + 1) (1 :: (n + 2) :: rest) L) =
      some (Q1 (n + 2) 2 (w0 (movers rest (rep (A + 7) [true, false] (cons false (rep x [true, false] L)))))) := by
  obtain ⟨s1, h1⟩ := bounce_f1 false 13 A (fun c L R => qr0_cells A c L R) (x + 1) n rest hr L
  rw [show A + 4 = A + 3 + 1 by omega] at h1
  obtain ⟨s2, h2⟩ := bounce_f0 true 9 (A + 3) (fun c L R => qr1_cells (A + 3) c L R) x n rest hr L
  rw [show A + 3 + 4 = A + 7 by omega] at h2
  exact ⟨_, steps_seq trans h1 h2⟩

/-- Q's walk over an odd mover `2j + 3` and the restart: the new transfer starts in S1 at the next mover `g + 1`
with fuel `4j + 6` (twice the walked gap). -/
theorem nest_tail_odd (j g : Nat) (X : Tape) :
    ∃ s, steps s (Q1 (2 * j + 3) 2 (w0 (mv (g + 1) X))) = some (Cfgm false (g + 1) 4 [4 * j + 6] (w0 X)) := by
  have h1 := bounce1 (2 * j + 2) 1 (w0 (mv (g + 1) X))
  have h2 := walk (j + 1) 0 3 (w0 (mv (g + 1) X))
  rw [show 0 + 2 * (j + 1) = 2 * j + 2 by omega, show 3 + 1 + 4 * (j + 1) = 4 * j + 4 + 4 by omega] at h2
  have h3 := restart_odd_gen (4 * j + 4) (g + 1) X
  unfold Q0 at h2
  simp only [rep_zero] at h2
  have e : Cfgm false (g + 1) 4 [4 * j + 6] (w0 X) = ⟨rep (4 * j + 4 + 2) [true, false] (w0 (rep 4 [true, false] (cons false (rep (g + 1) [true, false] (w0 X))))), blank, .E⟩ := rfl
  rw [e]
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- `restart_even_gen` in terms of Q's walk and `Cfgm`. -/
theorem restart_even (a g : Nat) (X : Tape) :
    ∃ s, steps s (Q0 1 (a + 2) (w0 (mv (g + 1) X))) = some (Cfgm false g 3 [a + 5] (w0 X)) := by
  have h := restart_even_gen a g X
  have pull : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
  have e : (⟨""" + RE_END + """, blank, .E⟩ : Config) = Cfgm false g 3 [a + 5] (w0 X) := by
    simp only [Cfgm, movers, mv, w0, pull, rep_succ, rep_zero, app_cons, app_nil]
  rw [e] at h
  exact ⟨_, h⟩

/-- Q's walk over an even mover `2j + 2` ends one pair short, and the restart takes one pair of the next mover:
the new transfer starts in S0 at the next mover `g + 1` (one pair taken) with fuel `4j + 7`. -/
theorem nest_tail_even (j g : Nat) (X : Tape) :
    ∃ s, steps s (Q1 (2 * j + 2) 2 (w0 (mv (g + 1) X))) = some (Cfgm false g 3 [4 * j + 7] (w0 X)) := by
  have h1 := bounce1 (2 * j + 1) 1 (w0 (mv (g + 1) X))
  have h2 := walk j 1 3 (w0 (mv (g + 1) X))
  rw [show 1 + 2 * j = 2 * j + 1 by omega, show 3 + 1 + 4 * j = 4 * j + 2 + 2 by omega] at h2
  obtain ⟨s3, h3⟩ := restart_even (4 * j + 2) g X
  rw [show 4 * j + 2 + 5 = 4 * j + 7 by omega] at h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩
'''

TAIL = r'''
/-- **Nesting, even fuel, odd next mover.** `M[x+2k+3 ..] 0 (A+1) M[2k+2, 2j+3, g+1, rest]` becomes the transfer
`M[g+1, rest ..] 0 4 M[4j+6]` (S1, fuel `2h`), above the frozen `1 (A+6k+10) M[x ..]`. -/
theorem nest_even_odd (A k x j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 3) (A + 1) ((2 * k + 2) :: (2 * j + 3) :: (g + 1) :: rest) L) =
      some (Cfgm false (g + 1) 4 [4 * j + 6]
        (w0 (movers rest (rep (A + 6 * k + 10) [true, false] (cons true (rep x [true, false] L)))))) := by
  have hr' : ∀ g' ∈ (g + 1) :: rest, 1 ≤ g' := by
    intro g' hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g' hg
  obtain ⟨s1, h1⟩ := nest_head_even A k x (2 * j + 1) ((g + 1) :: rest) hr' L
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega] at h1
  obtain ⟨s2, h2⟩ := nest_tail_odd j g (movers rest (rep (A + 6 * k + 10) [true, false] (cons true (rep x [true, false] L))))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Nesting, even fuel, even next mover.** The new transfer starts in S0: `M[g, rest ..] 0 3 M[4j+7]`. -/
theorem nest_even_even (A k x j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 3) (A + 1) ((2 * k + 2) :: (2 * j + 2) :: (g + 1) :: rest) L) =
      some (Cfgm false g 3 [4 * j + 7]
        (w0 (movers rest (rep (A + 6 * k + 10) [true, false] (cons true (rep x [true, false] L)))))) := by
  have hr' : ∀ g' ∈ (g + 1) :: rest, 1 ≤ g' := by
    intro g' hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g' hg
  obtain ⟨s1, h1⟩ := nest_head_even A k x (2 * j) ((g + 1) :: rest) hr' L
  obtain ⟨s2, h2⟩ := nest_tail_even j g (movers rest (rep (A + 6 * k + 10) [true, false] (cons true (rep x [true, false] L))))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Nesting, odd fuel, odd next mover.** As `nest_even_odd`, with Q frozen as a `0` and run `A + 6k + 13`. -/
theorem nest_odd_odd (A k x j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 4) (A + 1) ((2 * k + 3) :: (2 * j + 3) :: (g + 1) :: rest) L) =
      some (Cfgm false (g + 1) 4 [4 * j + 6]
        (w0 (movers rest (rep (A + 6 * k + 13) [true, false] (cons false (rep x [true, false] L)))))) := by
  have hr' : ∀ g' ∈ (g + 1) :: rest, 1 ≤ g' := by
    intro g' hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g' hg
  obtain ⟨s1, h1⟩ := nest_head_odd A k x (2 * j + 1) ((g + 1) :: rest) hr' L
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega] at h1
  obtain ⟨s2, h2⟩ := nest_tail_odd j g (movers rest (rep (A + 6 * k + 13) [true, false] (cons false (rep x [true, false] L))))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Nesting, odd fuel, even next mover.** -/
theorem nest_odd_even (A k x j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2 * k + 4) (A + 1) ((2 * k + 3) :: (2 * j + 2) :: (g + 1) :: rest) L) =
      some (Cfgm false g 3 [4 * j + 7]
        (w0 (movers rest (rep (A + 6 * k + 13) [true, false] (cons false (rep x [true, false] L)))))) := by
  have hr' : ∀ g' ∈ (g + 1) :: rest, 1 ≤ g' := by
    intro g' hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g' hg
  obtain ⟨s1, h1⟩ := nest_head_odd A k x (2 * j) ((g + 1) :: rest) hr' L
  obtain ⟨s2, h2⟩ := nest_tail_even j g (movers rest (rep (A + 6 * k + 13) [true, false] (cons false (rep x [true, false] L))))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Nesting, fuel 1, odd next mover.** -/
theorem nest_one_odd (A x j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2) (A + 1) (1 :: (2 * j + 3) :: (g + 1) :: rest) L) =
      some (Cfgm false (g + 1) 4 [4 * j + 6]
        (w0 (movers rest (rep (A + 7) [true, false] (cons false (rep x [true, false] L)))))) := by
  have hr' : ∀ g' ∈ (g + 1) :: rest, 1 ≤ g' := by
    intro g' hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g' hg
  obtain ⟨s1, h1⟩ := nest_head_one A x (2 * j + 1) ((g + 1) :: rest) hr' L
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega] at h1
  obtain ⟨s2, h2⟩ := nest_tail_odd j g (movers rest (rep (A + 7) [true, false] (cons false (rep x [true, false] L))))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Nesting, fuel 1, even next mover.** -/
theorem nest_one_even (A x j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (x + 2) (A + 1) (1 :: (2 * j + 2) :: (g + 1) :: rest) L) =
      some (Cfgm false g 3 [4 * j + 7]
        (w0 (movers rest (rep (A + 7) [true, false] (cons false (rep x [true, false] L)))))) := by
  have hr' : ∀ g' ∈ (g + 1) :: rest, 1 ≤ g' := by
    intro g' hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g' hg
  obtain ⟨s1, h1⟩ := nest_head_one A x (2 * j) ((g + 1) :: rest) hr' L
  obtain ⟨s2, h2⟩ := nest_tail_even j g (movers rest (rep (A + 7) [true, false] (cons false (rep x [true, false] L))))
  exact ⟨_, steps_seq trans h1 h2⟩

end H71372
'''


def main(path):
    import re
    gens = [prove(m, nm, s, e, count_first=True)[0] for nm, s, e in SEGS]
    stmt = gens[4].split(':= by')[0]
    RE_END = re.search(r'= some ⟨(.*), blank, \.E⟩', stmt, re.S).group(1)
    body = BODY.replace('""" + RE_END + """', RE_END)
    text = """import Drain

/-!
# The rebuild's nesting

Generated by `py/gen_nest.py` (`python3 py/gen_nest.py lean/Nest.lean`); do not edit by hand.

When the fuel `f` of a transfer is smaller than the gap and the right block has more movers behind the fuel mover,
the fuel runs out and the transfer nests (traced on a direct simulation: `M[20 ..] 0 4 M[6, 3, 7, 5]`):

1. `walkm` and `bounce0m` (`bounce1m`) run the transfer until the fuel mover has one pair, and `bounce_f1` empties it;
2. `bounce_f0`: the bounce on the empty fuel mover is an ordinary bounce at Q (Q's run grows by three, Q flips), but at
   the right end the empty mover disappears and the next mover of the right block, gap `h`, becomes the background of
   Q's walk: Q and its run stay behind, frozen (`1` after even fuel, `0` after odd, run `n0 + 3f + 3`, the left
   block's top gap `c - f - 1`);
3. Q walks over the `h` pairs (`bounce1`, `walk`);
4. one bounce restarts: for odd `h` the transfer `M[g ..] 0 4 M[2h]` (S1) on the right block's next mover `g`, for
   even `h` the transfer `M[g - 1 ..] 0 3 M[2h + 3]` (S0).

This is the README's nesting rule, for every fuel (`nest_even_*` for even fuel, `nest_odd_*` for odd fuel from 3,
`nest_one_*` for fuel 1), every left block and every right block in which the next mover `h` has at least two pairs
(odd `h` at least 3) and another mover `g` follows it. In the 11 nestings to 1.88·10^12 steps `h` is 124 or more.
-/

set_option linter.unusedSimpArgs false

namespace H71372
open TM

""" + '\n'.join(gens) + body + TAIL
    with open(path, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main(sys.argv[1])
