"""Generate lean/Bottom.lean: the rebuild's one-block moments, in 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---.

When the tape is one block of movers on the left end `0^inf 1`, every bounce is a sweep over the whole block: the
turn at the left end (`res_turn_gen`) adds a mover with a one-pair gap at the bottom (the reservoir), and the top gap
shrinks by one pair. When the top gap is used up, the next gap `h` becomes Q's walk, as in a nesting, and a transfer
starts on the gap after it.

usage: python3 py/gen_bottom.py lean/Bottom.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.symtm import prove  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

m = Machine.parse('1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---')
SEGS = [
    ('res_turn_gen', '0^inf 1 E> 0 R', '0^inf 1 0 0 1 1 F> R'),
]

BODY = r'''
/-- The left end of the tape below a one-block moment. -/
def Bot : Tape := cons true blank

theorem ones_ok (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (k : Nat) :
    ∀ g ∈ rest ++ List.replicate k 1, 1 ≤ g := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hr g h
  · have := List.eq_of_mem_replicate h; omega

/-- **One bounce of a one-block moment**: the top gap shrinks by one pair and the reservoir gets a mover with one
pair at the bottom. -/
theorem res_step (n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ s, steps s ⟨movers ((n + 2) :: rest) Bot, blank, .E⟩ =
      some ⟨movers ((n + 1) :: (rest ++ [1])) Bot, blank, .E⟩ := by
  have h := bounce_gen _ _ _ false (fun R => res_turn_gen R) n rest hr
  rw [show (n + 1) :: (rest ++ [1]) = ((n + 1) :: rest) ++ [1] by simp, movers_append]
  exact ⟨_, h⟩

/-- `k` bounces of a one-block moment. -/
theorem res_drain (k n : Nat) : ∀ (rest : List Nat), (∀ g ∈ rest, 1 ≤ g) →
    ∃ s, steps s ⟨movers ((n + k + 1) :: rest) Bot, blank, .E⟩ =
      some ⟨movers ((n + 1) :: (rest ++ List.replicate k 1)) Bot, blank, .E⟩ := by
  induction k with
  | zero => intro rest _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro rest hr
    obtain ⟨s1, h1⟩ := res_step (n + k) rest hr
    obtain ⟨s2, h2⟩ := ih (rest ++ [1]) (ones_ok rest hr 1)
    rw [show n + k + 2 = n + (k + 1) + 1 by omega] at h1
    rw [List.append_assoc, show [1] ++ List.replicate k 1 = List.replicate (k + 1) 1 by
      simp [List.replicate_succ]] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

/-- As `bounce_f1`, with the turn at the left end: the top mover is left with no pairs. -/
theorem res_f1 (n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ s, steps s ⟨movers (1 :: (n + 2) :: rest) Bot, blank, .E⟩ =
      some ⟨movers (0 :: (n + 2) :: (rest ++ [1])) Bot, blank, .E⟩ := by
  have hg : ∀ g ∈ 1 :: (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | rfl | hg
    · omega
    · omega
    · exact hr g hg
  have h1 := left_all (1 :: (n + 2) :: rest) hg Bot blank
  have h2 := res_turn_gen (swL (1 :: (n + 2) :: rest).reverse blank)
  have hp : ∀ g ∈ rest.reverse, 1 ≤ g := fun g hg' => hr g (List.mem_reverse.mp hg')
  have h3 := (right_gen rest.reverse hp n (swL [1] blank)
    (cons true (cons true (cons false (cons false (cons true blank)))))).2
  rw [List.reverse_reverse] at h3
  have h4 := end1_gen n (movers rest (mv 1 Bot))
  have hrev : (1 :: (n + 2) :: rest).reverse = (rest.reverse ++ [n + 2]) ++ [1] := by simp
  rw [hrev, swL_append] at h1 h2
  rw [cons_false_blank] at h1
  have e : movers (0 :: (n + 2) :: (rest ++ [1])) Bot = movers (0 :: (n + 2) :: rest) (mv 1 Bot) := by
    simp only [movers, movers_append]
  rw [e]
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

/-- As `bounce_f0`, with the turn at the left end: the empty top mover disappears and the next gap becomes the
background of Q's walk. -/
theorem res_f0 (n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ s, steps s ⟨movers (0 :: (n + 2) :: rest) Bot, blank, .E⟩ =
      some (Q1 (n + 2) 2 (w0 (movers (rest ++ [1]) Bot))) := by
  have hg : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h0 := lm0 (movers ((n + 2) :: rest) Bot) blank
  have h1 := left_all ((n + 2) :: rest) hg Bot (W 0 blank)
  have h2 := res_turn_gen (swL ((n + 2) :: rest).reverse (W 0 blank))
  have hp : ∀ g ∈ rest.reverse, 1 ≤ g := fun g hg' => hr g (List.mem_reverse.mp hg')
  have h3 := (right_gen rest.reverse hp n (W 0 blank)
    (cons true (cons true (cons false (cons false (cons true blank)))))).2
  rw [List.reverse_reverse] at h3
  have h4 := end0_gen n (movers rest (mv 1 Bot))
  have hrev : ((n + 2) :: rest).reverse = rest.reverse ++ [n + 2] := by simp
  rw [hrev] at h1 h2
  rw [cons_false_blank] at h0
  have e : movers (rest ++ [1]) Bot = movers rest (mv 1 Bot) := by simp only [movers, movers_append]
  rw [e]
  unfold Q1
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))⟩

/-- **A one-block moment, odd next gap.** The tape is one block `M[G+1, 2j+3, g+1, rest]` on the left end: the top
gap drains into the reservoir (`G + 3` new one-pair movers at the bottom), Q walks over `2j + 3`, and the transfer
`M[g+1, rest ..] 0 4 M[4j+6]` starts (S1, fuel twice the walked gap). -/
theorem bottom_odd (G j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ s, steps s ⟨movers ((G + 1) :: (2 * j + 3) :: (g + 1) :: rest) Bot, blank, .E⟩ =
      some (Cfgm false (g + 1) 4 [4 * j + 6] (w0 (movers (rest ++ List.replicate (G + 2) 1) Bot))) := by
  have hr1 : ∀ x ∈ (2 * j + 3) :: (g + 1) :: rest, 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact hr x hx
  obtain ⟨s1, h1⟩ := res_drain G 0 _ hr1
  rw [show 0 + G + 1 = G + 1 by omega, show 0 + 1 = 1 by omega] at h1
  have hr2 : ∀ x ∈ (g + 1) :: (rest ++ List.replicate G 1), 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | hx | hx
    · omega
    · exact hr x hx
    · omega
  obtain ⟨s2, h2⟩ := res_f1 (2 * j + 1) ((g + 1) :: (rest ++ List.replicate G 1)) hr2
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega] at h2
  have hr3 : ∀ x ∈ (g + 1) :: (rest ++ List.replicate G 1) ++ [1], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | hx | hx | rfl
    · omega
    · exact hr x hx
    · omega
    · omega
  obtain ⟨s3, h3⟩ := res_f0 (2 * j + 1) ((g + 1) :: (rest ++ List.replicate G 1) ++ [1]) hr3
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega] at h3
  obtain ⟨s4, h4⟩ := nest_tail_odd j g (movers (rest ++ List.replicate (G + 2) 1) Bot)
  have e : movers ((g + 1) :: (rest ++ List.replicate G 1) ++ [1] ++ [1]) Bot
      = mv (g + 1) (movers (rest ++ List.replicate (G + 2) 1) Bot) := by
    simp only [List.cons_append, movers, List.append_assoc, List.replicate_succ', List.singleton_append]
  rw [e] at h3
  simp only [List.cons_append] at h1 h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

/-- **A one-block moment, even next gap.** As `bottom_odd`; Q's walk over `2j + 2` ends one pair short and the
transfer `M[g, rest ..] 0 3 M[4j+7]` starts (S0, one pair taken). -/
theorem bottom_even (G j g : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ s, steps s ⟨movers ((G + 1) :: (2 * j + 2) :: (g + 1) :: rest) Bot, blank, .E⟩ =
      some (Cfgm false g 3 [4 * j + 7] (w0 (movers (rest ++ List.replicate (G + 2) 1) Bot))) := by
  have hr1 : ∀ x ∈ (2 * j + 2) :: (g + 1) :: rest, 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact hr x hx
  obtain ⟨s1, h1⟩ := res_drain G 0 _ hr1
  rw [show 0 + G + 1 = G + 1 by omega, show 0 + 1 = 1 by omega] at h1
  have hr2 : ∀ x ∈ (g + 1) :: (rest ++ List.replicate G 1), 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | hx | hx
    · omega
    · exact hr x hx
    · omega
  obtain ⟨s2, h2⟩ := res_f1 (2 * j) ((g + 1) :: (rest ++ List.replicate G 1)) hr2
  have hr3 : ∀ x ∈ (g + 1) :: (rest ++ List.replicate G 1) ++ [1], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | hx | hx | rfl
    · omega
    · exact hr x hx
    · omega
    · omega
  obtain ⟨s3, h3⟩ := res_f0 (2 * j) ((g + 1) :: (rest ++ List.replicate G 1) ++ [1]) hr3
  obtain ⟨s4, h4⟩ := nest_tail_even j g (movers (rest ++ List.replicate (G + 2) 1) Bot)
  have e : movers ((g + 1) :: (rest ++ List.replicate G 1) ++ [1] ++ [1]) Bot
      = mv (g + 1) (movers (rest ++ List.replicate (G + 2) 1) Bot) := by
    simp only [List.cons_append, movers, List.append_assoc, List.replicate_succ', List.singleton_append]
  rw [e] at h3
  simp only [List.cons_append] at h1 h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

end H71372
'''


def main(path):
    gens = [prove(m, nm, s, e, count_first=True)[0] for nm, s, e in SEGS]
    text = """import Unnest

/-!
# The rebuild's one-block moments

Generated by `py/gen_bottom.py` (`python3 py/gen_bottom.py lean/Bottom.lean`); do not edit by hand.

At a one-block moment the tape is `0^inf 1` and one block of movers `M[G, h, g, rest]` (the top gap first), the head
at the right end. Every bounce sweeps over the whole block: at the left end the head turns (`res_turn_gen`, 9 steps)
and leaves a mover with one pair at the bottom of the block, and on the way back the top gap loses one pair
(`res_step`, `res_drain`: the top gap drains into the reservoir). When the top gap is down to one pair, `res_f1`
empties it and `res_f0` makes the next gap `h` the background of Q's walk, as in a nesting; Q walks over `h` and a
transfer starts on `g` (`nest_tail_odd`, `nest_tail_even`). `bottom_odd`, `bottom_even`: for odd `h` the transfer
`M[g ..] 0 4 M[2h]` (S1), for even `h` the transfer `M[g - 1 ..] 0 3 M[2h + 3]` (S0), with `G + 1` more one-pair movers
at the bottom of the block. This is the README's rule for a one-block moment.
-/

set_option linter.unusedSimpArgs false

namespace H71372
open TM

""" + '\n'.join(gens) + BODY
    with open(path, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main(sys.argv[1])
