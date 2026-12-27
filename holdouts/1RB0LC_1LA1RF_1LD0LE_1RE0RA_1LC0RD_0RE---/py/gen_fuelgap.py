"""Generate lean/FuelGap.lean: a transfer whose fuel ends with the gap (f = g + 1), in
1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---.

usage: python3 py/gen_fuelgap.py lean/FuelGap.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.symtm import prove  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

m = Machine.parse('1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---')
SEGS = [
    ('fg_solo_gen', 'Y 0 0 1 1 0 1 (01)^a+3 0 0 1 1 0 0 1 E> 0^inf', 'Y 1 0 0 1 1 0 (01)^a+7 1 (01)^2 E> 0^inf'),
    ('restart_any_gen', 'Z 0 0 1 1 0 0 (01)^a+4 E> 0^inf', 'Z 0 (01)^4 0 0 1 1 0 (01)^a+2 E> 0^inf'),
]

BODY = r'''
/-- As `bounce_f1`, with any turn on the left (`hY`, E in, D out): the fuel mover is left with no pairs. -/
theorem bounceY_f1 (Y Y' : Tape) (s : Nat) (hY : ∀ R : Tape, steps s ⟨Y, cons false R, .E⟩ = some ⟨Y', R, .D⟩)
    (n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ t, steps t ⟨movers (1 :: (n + 2) :: rest) Y, blank, .E⟩ =
      some ⟨movers (0 :: (n + 2) :: rest) (cons true (cons false (cons true Y'))), blank, .E⟩ := by
  have hg : ∀ g ∈ 1 :: (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | rfl | hg
    · omega
    · omega
    · exact hr g hg
  have h1 := left_all (1 :: (n + 2) :: rest) hg Y blank
  have h2 := hY (swL (1 :: (n + 2) :: rest).reverse blank)
  have hp : ∀ g ∈ rest.reverse, 1 ≤ g := fun g hg' => hr g (List.mem_reverse.mp hg')
  have h3 := right_all rest.reverse hp n Y' (swL [1] blank)
  rw [List.reverse_reverse] at h3
  have h4 := end1_gen n (movers rest (cons true (cons false (cons true Y'))))
  have hrev : (1 :: (n + 2) :: rest).reverse = (rest.reverse ++ [n + 2]) ++ [1] := by simp
  rw [hrev, swL_append] at h1 h2
  rw [cons_false_blank] at h1
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

/-- As `bounce_f0`, with any turn on the left: the empty fuel mover goes, and the next mover of the right block
becomes the background of Q's walk. -/
theorem bounceY_f0 (Y Y' : Tape) (s : Nat) (hY : ∀ R : Tape, steps s ⟨Y, cons false R, .E⟩ = some ⟨Y', R, .D⟩)
    (n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ t, steps t ⟨movers (0 :: (n + 2) :: rest) Y, blank, .E⟩ =
      some (Q1 (n + 2) 2 (w0 (movers rest (cons true (cons false (cons true Y')))))) := by
  have hg : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h0 := lm0 (movers ((n + 2) :: rest) Y) blank
  have h1 := left_all ((n + 2) :: rest) hg Y (W 0 blank)
  have h2 := hY (swL ((n + 2) :: rest).reverse (W 0 blank))
  have hp : ∀ g ∈ rest.reverse, 1 ≤ g := fun g hg' => hr g (List.mem_reverse.mp hg')
  have h3 := right_all rest.reverse hp n Y' (W 0 blank)
  rw [List.reverse_reverse] at h3
  have h4 := end0_gen n (movers rest (cons true (cons false (cons true Y'))))
  have hrev : ((n + 2) :: rest).reverse = rest.reverse ++ [n + 2] := by simp
  rw [hrev] at h1 h2
  rw [cons_false_blank] at h0
  unfold Q1
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))⟩

/-- **The fuel's last two bounces when it ends with the gap**, movers behind the fuel mover: Q is at the left
block's mover (`c = 0`) with the fuel at one pair. `turnC_gen` empties the fuel; `turnD_gen` makes Q and the run a
mover with gap `a + 7` (`afterD`) at the bottom of the right block, a `1` below it, and Q walks on the right
block's next mover `n + 2`. -/
theorem fg_turns (a n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm true 0 (a + 3) (1 :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (mv (a + 7) (cons true L))))) := by
  have hC := turnC_gen a L
  obtain ⟨s1, h1⟩ := bounceY_f1 _ _ _ (fun R => hC R) n rest hr
  have hD := turnD_gen a L
  obtain ⟨s2, h2⟩ := bounceY_f0 _ _ _ (fun R => hD R) n rest hr
  rw [afterD] at h2
  exact ⟨_, steps_seq trans h1 h2⟩

/-- As `fg_turns` with no mover behind the fuel mover: Q walks on the new mover `a + 7` itself. -/
theorem fg_turns_solo (a : Nat) (L : Tape) :
    ∃ s, steps s (Cfgm true 0 (a + 3) [1] (w0 L)) = some (Q1 (a + 7) 2 (w0 (cons true L))) := by
  have h := fg_solo_gen a L
  have pull : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
  simp only [Cfgm, Q1, movers, mv, w0, rep_succ, rep_zero, app_cons, app_nil, pull] at h ⊢
  exact ⟨_, h⟩

/-- Q's walk over an odd gap `2j + 3` and the restart, whatever lies below the gap: a transfer starts in S1 on no
pairs (`c = 0`) with fuel `4j + 6`. -/
theorem tail_any_odd (j : Nat) (T : Tape) :
    ∃ s, steps s (Q1 (2 * j + 3) 2 (w0 T)) = some (Cfgm false 0 4 [4 * j + 6] T) := by
  have h1 := bounce1 (2 * j + 2) 1 (w0 T)
  have h2 := walk (j + 1) 0 3 (w0 T)
  rw [show 0 + 2 * (j + 1) = 2 * j + 2 by omega, show 3 + 1 + 4 * (j + 1) = 4 * j + 4 + 4 by omega] at h2
  have h3 := restart_any_gen (4 * j + 4) T
  unfold Q0 at h2
  simp only [rep_zero] at h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- From the transfer start (S1, odd gap `2k + 1`, fuel `2k + 2`) to the fuel's last bounce: `walkm`, `bounce0m`. -/
theorem fg_lead (k : Nat) (gs : List Nat) (hr : ∀ g ∈ gs, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) 4 ((2 * k + 2) :: gs) L) = some (Cfgm true 0 (6 * k + 4 + 3) (1 :: gs) L) := by
  have h1 := walkm k 1 3 0 gs hr L
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show 0 + 2 * k + 2 = 2 * k + 2 by omega,
    show 3 + 1 + 6 * k = (6 * k + 3) + 1 by omega] at h1
  have h2 := bounce0m (6 * k + 3) 0 0 gs hr L
  rw [show 6 * k + 3 + 4 = 6 * k + 4 + 3 by omega] at h2
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Fuel ends with the gap, movers behind the fuel.** `M[2k+1 ..] 0 4 M[2k+2, n+2, rest]`: the gap and the fuel
run out together; Q and its run of `6k + 7` pairs become a mover `6k + 11` (`3g + 8`) at the bottom of the right
block, which now lies on a `1` above the left block, and Q walks on `n + 2`. -/
theorem fuel_gap_head (k n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) 4 ((2 * k + 2) :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (mv (6 * k + 11) (cons true L))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  obtain ⟨s1, h1⟩ := fg_lead k ((n + 2) :: rest) hr' (w0 L)
  obtain ⟨s2, h2⟩ := fg_turns (6 * k + 4) n rest hr L
  rw [show 6 * k + 4 + 7 = 6 * k + 11 by omega] at h2
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Fuel ends with the gap, odd next mover** (`fuel_gap_head`, `nest_tail_odd`): the transfer
`M[g+1, rest .. 6k+11] 0 4 M[4j+6]` starts (S1), the right block's other movers and the new mover `6k + 11` being
its left block, on a `1` above the old left block. -/
theorem fuel_gap_odd (k j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) 4 ((2 * k + 2) :: (2 * j + 3) :: (g + 1) :: rest) (w0 L)) =
      some (Cfgm false (g + 1) 4 [4 * j + 6] (w0 (movers rest (mv (6 * k + 11) (cons true L))))) := by
  have hr' : ∀ x ∈ (g + 1) :: rest, 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | hx
    · omega
    · exact hr x hx
  obtain ⟨s1, h1⟩ := fuel_gap_head k (2 * j + 1) ((g + 1) :: rest) hr' L
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega] at h1
  obtain ⟨s2, h2⟩ := nest_tail_odd j g (movers rest (mv (6 * k + 11) (cons true L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Fuel ends with the gap, even next mover**: the transfer `M[g, rest .. 6k+11] 0 3 M[4j+7]` starts (S0). -/
theorem fuel_gap_even (k j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) 4 ((2 * k + 2) :: (2 * j + 2) :: (g + 1) :: rest) (w0 L)) =
      some (Cfgm false g 3 [4 * j + 7] (w0 (movers rest (mv (6 * k + 11) (cons true L))))) := by
  have hr' : ∀ x ∈ (g + 1) :: rest, 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | hx
    · omega
    · exact hr x hx
  obtain ⟨s1, h1⟩ := fuel_gap_head k (2 * j) ((g + 1) :: rest) hr' L
  obtain ⟨s2, h2⟩ := nest_tail_even j g (movers rest (mv (6 * k + 11) (cons true L)))
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Fuel ends with the gap, nothing behind the fuel.** `M[2k+1, m+2 ..] 0 4 M[2k+2]`: Q and its run become a
mover `6k + 11` on a `1`; Q walks over it, and the transfer that restarts on the `1` (`unnest_own1` with run 0)
leaves `M[m ..] 0 2 M[12k+21, 4]` (S2, two pairs of `m + 2` taken). The run's `12k + 22` pairs are twice the new
mover, as in a nesting. -/
theorem fuel_gap_solo (k m : Nat) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) 4 [2 * k + 2] (w0 (mv (m + 2) Y))) =
      some (Cfgm false m 2 [12 * k + 21, 4] (w0 Y)) := by
  obtain ⟨s1, h1⟩ := fg_lead k [] (by simp) (w0 (mv (m + 2) Y))
  obtain ⟨s2, h2⟩ := fg_turns_solo (6 * k + 4) (mv (m + 2) Y)
  obtain ⟨s3, h3⟩ := tail_any_odd (3 * k + 4) (cons true (mv (m + 2) Y))
  rw [show 2 * (3 * k + 4) + 3 = 6 * k + 4 + 7 by omega, show 4 * (3 * k + 4) + 6 = 12 * k + 20 + 2 * 0 + 2 by omega] at h3
  obtain ⟨s4, h4⟩ := unnest_own1 2 0 m (12 * k + 20) [] (by simp) Y
  rw [show 12 * k + 20 + 1 = 12 * k + 21 by omega, show 2 + 6 * 0 + 2 = 4 by omega] at h4
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

end H71372
'''


def main(path):
    gens = [prove(m, nm, s, e, count_first=True)[0] for nm, s, e in SEGS]
    text = """import Bottom

/-!
# The rebuild's boundary: the fuel ends with the gap

Generated by `py/gen_fuelgap.py` (`python3 py/gen_fuelgap.py lean/FuelGap.lean`); do not edit by hand.

A transfer `M[g ..] 0 4 M[f, ..]` (S1) whose fuel is exactly one pair longer than an odd gap, `f = g + 1`, is
neither a copy (the fuel would have to be longer) nor a drain or nesting (shorter): the gap and the fuel run out
on the same bounce. Traced on direct simulations (`M[17 ..] 0 4 M[18]`, `M[5 ..] 0 4 M[6, 10, 14, 3, 5]`) and seen
twice in the run (bounce 100, `M[1 ..] 0 4 M[2, 34, 40 ..]`; bounce 10,769, `M[1617, 388 ..] 0 4 M[1618]`).
`walkm` and `bounce0m` bring Q against the left block's mover with the fuel at one pair (`fg_lead`). Then
`turnC_gen` empties the fuel (`bounceY_f1`, `bounce_f1` with any turn) and `turnD_gen` turns Q and its run of
`3g + 4` pairs into a mover `3g + 8` with a `1` below it; the empty fuel mover goes and Q walks on the right
block's next mover (`bounceY_f0`, `fg_turns`). The right block's movers and the new one are now a level of their
own, on a `1` above the old left block:

* `fuel_gap_odd`, `fuel_gap_even`: with movers behind the fuel, Q walks over the next one `h` and a transfer starts
  on the one after it, as in a nesting (`nest_tail_odd`, `nest_tail_even`);
* `fuel_gap_solo`: with nothing behind the fuel, Q walks over the new mover itself (`tail_any_odd`), the restart
  (`restart_any_gen`, the nesting's restart with anything below) starts a transfer on the frozen `1` with no pairs,
  and `unnest_own1` (run 0) makes it the right block's gap `4`: `M[m+2 ..] 0 4 M[g+1]` becomes
  `M[m ..] 0 2 M[6g+15, 4]`, as at bounce 10,769 (`M[386 ..] 0 2 M[9717, 4]`).
-/

set_option linter.unusedSimpArgs false

namespace H71372
open TM

""" + '\n'.join(gens) + BODY
    with open(path, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main(sys.argv[1])
