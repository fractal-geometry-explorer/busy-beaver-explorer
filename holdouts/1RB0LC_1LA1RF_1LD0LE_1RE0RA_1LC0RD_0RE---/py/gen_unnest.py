"""Generate lean/Unnest.lean: toward the rebuild's un-nesting, in 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---.

After a nesting the old transfer stays frozen below the new level: its Q (a bit), its run `r` and the old left block.
When the new level copies its last gap, the next "gap" below it is the frozen run. `copy_even_any` and
`copy_odd_any` are `copy_even` and `copy_odd` with any tape below the next gap; the only turn that looks below it
(`turnE_gen`) is replaced by `turnE_any_gen`, which does not.

usage: python3 py/gen_unnest.py lean/Unnest.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.symtm import prove  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

m = Machine.parse('1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---')
SEGS = [
    ('turnE_any_gen', 'Y (01)^x+1 1 E> 0 R', 'Y (01)^x 0 0 1 0 D> R'),
    ('frozen_gap1_gen', 'Y 0 0 1 1 0 (01)^m+2 1 0 (01)^a+2 E> 0 R',
     'Y 0 0 1 1 0 (01)^m 0 0 1 0 1 0 0 1 1 0 0 (10)^a D> R'),
    ('frozen_gap0_gen', 'Y 0 0 1 1 0 (01)^m+1 0 0 (01)^a+2 E> 0 R', 'Y 0 0 1 1 0 (01)^m+1 1 0 0 1 1 0 0 (10)^a D> R'),
    ('frozen_merge_gen', 'Y 0 0 1 1 0 (01)^m 1 1 (01)^a+2 E> 0 R', 'Y 0 0 1 1 0 (01)^m 0 1 0 (10)^a+2 D> R'),
]

BODY = r'''
/-- **The copy of a gap with anything below the next gap** (`copy_even` with `mv (x+1) Z` replaced by
`rep (x+1) [true, false] Y`): the next transfer starts on the `x + 1` pairs, whatever lies below them. -/
theorem copy_even_any (k n x a : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k) (a + 2) ((n + 2 * k + 3) :: rest) (w0 (rep (x + 1) [true, false] Y)))
      = some (Cfgm false (x + 1) 4 ((n + 1) :: (rest ++ [a + 6 * k + 2])) Y) := by
  have h1 := walkm k 0 (a + 1) (n + 1) rest hr (w0 (rep (x + 1) [true, false] Y))
  rw [show 0 + 2 * k = 2 * k by omega, show n + 1 + 2 * k + 2 = n + 2 * k + 3 by omega,
    show a + 1 + 1 + 6 * k = (a + 6 * k) + 2 by omega, show n + 1 + 2 = (n + 1) + 2 by omega] at h1
  have hA := turnA_gen (a + 6 * k) (rep (x + 1) [true, false] Y)
  have h2 := bounce_gen _ _ _ true (fun R => hA R) (n + 1) rest hr
  rw [afterA] at h2
  have hB := turnB_gen (rep (x + 1) [true, false] Y)
  have h3 := bounce_gen _ _ _ true (fun R => hB R) n (rest ++ [a + 6 * k + 2]) (gaps_ok rest hr _ (by omega))
  have e2 : movers ((n + 1 + 1) :: rest) (mv (a + 6 * k + 2) (cons true (cons true (cons true (cons false (cons false (rep (x + 1) [true, false] Y)))))))
      = movers ((n + 2) :: (rest ++ [a + 6 * k + 2])) (cons true (cons true (cons true (cons false (cons false (rep (x + 1) [true, false] Y)))))) := by
    simp only [movers, movers_append]
  rw [e2] at h2
  unfold Cfgm at h1 ⊢
  simp only [rep_zero] at h1
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **As `copy_odd`, with anything below the next gap.** -/
theorem copy_odd_any (k n x a : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (a + 2) ((n + 2 * k + 5) :: rest) (w0 (rep (x + 1) [true, false] Y)))
      = some (Cfgm false x 3 ((n + 1) :: (rest ++ [a + 6 * k + 9])) Y) := by
  have h1 := walkm k 1 (a + 1) (n + 3) rest hr (w0 (rep (x + 1) [true, false] Y))
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show n + 3 + 2 * k + 2 = n + 2 * k + 5 by omega,
    show a + 1 + 1 + 6 * k = (a + 1 + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (a + 1 + 6 * k) 0 (n + 3) rest hr (w0 (rep (x + 1) [true, false] Y))
  rw [show a + 1 + 6 * k + 4 = (a + 2 + 6 * k) + 3 by omega] at h2
  have hC := turnC_gen (a + 2 + 6 * k) (rep (x + 1) [true, false] Y)
  have h3 := bounce_gen _ _ _ true (fun R => hC R) (n + 2) rest hr
  have hD := turnD_gen (a + 2 + 6 * k) (rep (x + 1) [true, false] Y)
  have h4 := bounce_gen _ _ _ true (fun R => hD R) (n + 1) rest hr
  rw [afterD] at h4
  have e4 : movers ((n + 1 + 1) :: rest) (mv (a + 2 + 6 * k + 7) (cons true (rep (x + 1) [true, false] Y)))
      = movers ((n + 2) :: (rest ++ [a + 6 * k + 9])) (cons true (rep (x + 1) [true, false] Y)) := by
    simp only [movers, movers_append, show a + 2 + 6 * k + 7 = a + 6 * k + 9 by omega]
  rw [e4] at h4
  have hE := turnE_any_gen x Y
  have h5 := bounce_gen _ _ _ true (fun R => hE R) n (rest ++ [a + 6 * k + 9]) (gaps_ok rest hr _ (by omega))
  unfold Cfgm at h1 h2 ⊢
  simp only [rep_zero] at h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5)))⟩


theorem rotU (n : Nat) (s : Tape) : cons true (rep n [false, true] s) = rep n [true, false] (cons true s) := by
  simpa using rep_rotate n [true] [false, true] [true, false] rfl s

theorem pullU (n : Nat) (s : Tape) :
    rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
  have e := rep_app_comm n [true, false] s
  simpa only [app_cons, app_nil, rep_succ] using e

/-- **The frozen run's copy ends with Q against a frozen `1`** (`c = 0`): one bounce (`frozen_gap1_gen`) makes the
run a gap `a + 2` of its own at the far end of the right block, and the old transfer goes on in S2 on its left
block's top gap, two pairs taken. -/
theorem unnest_gap1 (a m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false 0 (a + 2) ((n + 2) :: rest) (cons true (rep (m + 2) [true, false] (w0 Y)))) =
      some (Cfgm false m 2 ((n + 1) :: (rest ++ [a + 2])) (w0 Y)) := by
  have hT := frozen_gap1_gen a m Y
  have h := bounce_gen _ _ _ true (fun R => hT R) n rest hr
  simp only [Cfgm, movers, movers_append, mv, w0, rotU, pullU, rep_succ, rep_zero, app_cons, app_nil] at h ⊢
  exact ⟨_, h⟩

/-- As `unnest_gap1` with a frozen `0`: two bounces (`frozen_gap0_gen`, then `turnE_any_gen`); the old transfer goes
on in S0, one pair taken. -/
theorem unnest_gap0 (a m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false 0 (a + 2) ((n + 3) :: rest) (cons false (rep (m + 1) [true, false] (w0 Y)))) =
      some (Cfgm false m 3 ((n + 1) :: (rest ++ [a + 2])) (w0 Y)) := by
  have hT := frozen_gap0_gen a m Y
  have h1 := bounce_gen _ _ _ true (fun R => hT R) (n + 1) rest hr
  have hr' : ∀ g ∈ rest ++ [a + 2], 1 ≤ g := by
    intro g hg; rcases List.mem_append.mp hg with h | h
    · exact hr g h
    · simp at h; omega
  have hE := turnE_any_gen m (w0 Y)
  have h2 := bounce_gen _ _ _ true (fun R => hE R) n (rest ++ [a + 2]) hr'
  have e : movers ((n + 1 + 1) :: rest) (cons true (cons false (cons true (rep a [false, true] (cons false (cons false
      (cons true (cons true (cons false (cons false (cons true (rep (m + 1) [true, false] (w0 Y)))))))))))))
      = movers ((n + 2) :: (rest ++ [a + 2])) (cons true (rep (m + 1) [true, false] (w0 Y))) := by
    simp only [movers, movers_append, mv, w0, rotU, pullU, rep_succ, rep_zero, app_cons, app_nil]
  simp only [w0] at e h1
  rw [e] at h1
  unfold Cfgm
  simp only [rep_zero, w0] at h2 ⊢
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **The frozen run's copy ends with Q (a `1`) against a frozen `1`** (`c = 0` after one more bounce): one bounce
(`frozen_merge_gen`) merges the run, Q, the frozen `1` and the old left block's top gap `m` into one gap
`m + a + 5` at the far end of the right block: the two levels are one block. -/
theorem unnest_merge1 (a m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm true 0 (a + 2) ((n + 2) :: rest) (cons true (rep m [true, false] (w0 Y)))) =
      some ⟨movers ((n + 1) :: (rest ++ [m + a + 5])) Y, blank, .E⟩ := by
  have hT := frozen_merge_gen a m Y
  have h := bounce_gen _ _ _ true (fun R => hT R) n rest hr
  rw [show m + a + 5 = (a + 2) + (m + 3) by omega]
  simp only [Cfgm, movers, movers_append, mv, w0, rotU, pullU, rep_add, rep_succ, rep_zero, app_cons, app_nil] at h ⊢
  exact ⟨_, h⟩

/-- With a frozen `0` the configuration is already one block: Q (a `1`), the frozen `0` and the gaps on both sides
read as one gap `a + m + 1`. -/
theorem unnest_merge0 (a m : Nat) (gs : List Nat) (Y : Tape) :
    Cfgm true 0 a gs (cons false (rep m [true, false] (w0 Y))) = ⟨movers (gs ++ [a + m + 1]) Y, blank, .E⟩ := by
  rw [show a + m + 1 = a + (m + 1) by omega]
  simp only [Cfgm, movers, movers_append, mv, w0, rep_add, rep_succ, rep_zero, app_cons, app_nil, pullU]

/-- **Un-nesting, even remainder, frozen `1`.** From the transfer start on the frozen run with `2k` pairs left
(`A + 2` = 4 for S1, 3 for S0): the run becomes the right block's last gap `A + 6k + 2`, and the old transfer goes on
in S2 on `M[m ..]`. -/
theorem unnest_own1 (A k m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k) (A + 2) ((n + 2 * k + 2) :: rest) (cons true (rep (m + 2) [true, false] (w0 Y)))) =
      some (Cfgm false m 2 ((n + 1) :: (rest ++ [A + 6 * k + 2])) (w0 Y)) := by
  have h1 := walkm k 0 (A + 1) n rest hr (cons true (rep (m + 2) [true, false] (w0 Y)))
  rw [show 0 + 2 * k = 2 * k by omega, show A + 1 + 1 + 6 * k = A + 6 * k + 2 by omega,
    show A + 1 + 1 = A + 2 by omega] at h1
  obtain ⟨s2, h2⟩ := unnest_gap1 (A + 6 * k) m n rest hr Y
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Un-nesting, even remainder, frozen `0`.** The old transfer goes on in S0 on `M[m + 1 ..]`, one pair taken. -/
theorem unnest_own0 (A k m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k) (A + 2) ((n + 2 * k + 3) :: rest) (cons false (rep (m + 1) [true, false] (w0 Y)))) =
      some (Cfgm false m 3 ((n + 1) :: (rest ++ [A + 6 * k + 2])) (w0 Y)) := by
  have h1 := walkm k 0 (A + 1) (n + 1) rest hr (cons false (rep (m + 1) [true, false] (w0 Y)))
  rw [show 0 + 2 * k = 2 * k by omega, show A + 1 + 1 + 6 * k = A + 6 * k + 2 by omega,
    show A + 1 + 1 = A + 2 by omega, show n + 1 + 2 * k + 2 = n + 2 * k + 3 by omega,
    show n + 1 + 2 = n + 3 by omega] at h1
  obtain ⟨s2, h2⟩ := unnest_gap0 (A + 6 * k) m n rest hr Y
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **Un-nesting, odd remainder, frozen `1`.** From `2k + 1` pairs left: `walkm`, `bounce0m`, `unnest_merge1`; the
run, Q, the frozen `1` and `m` become the right block's last gap `m + A + 6k + 8`, and the old left block's other
movers follow it: one block. -/
theorem unnest_join1 (A k m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (A + 2) ((n + 2 * k + 3) :: rest) (cons true (rep m [true, false] (w0 Y)))) =
      some ⟨movers ((n + 1) :: (rest ++ [m + A + 6 * k + 8])) Y, blank, .E⟩ := by
  have h1 := walkm k 1 (A + 1) (n + 1) rest hr (cons true (rep m [true, false] (w0 Y)))
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show A + 1 + 1 + 6 * k = A + 6 * k + 1 + 1 by omega,
    show A + 1 + 1 = A + 2 by omega, show n + 1 + 2 * k + 2 = n + 2 * k + 3 by omega,
    show n + 1 + 2 = n + 1 + 2 by omega, show (1 : Nat) = 0 + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k + 1) 0 (n + 1) rest hr (cons true (rep m [true, false] (w0 Y)))
  rw [show A + 6 * k + 1 + 4 = A + 6 * k + 3 + 2 by omega, show n + 1 + 1 = n + 2 by omega] at h2
  obtain ⟨s3, h3⟩ := unnest_merge1 (A + 6 * k + 3) m n rest hr Y
  rw [show m + (A + 6 * k + 3) + 5 = m + A + 6 * k + 8 by omega] at h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **Un-nesting, odd remainder, frozen `0`.** `walkm` and `bounce0m`, and the configuration is one block with the
right block's last gap `A + 6k + m + 6`. -/
theorem unnest_join0 (A k m n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (A + 2) ((n + 2 * k + 3) :: rest) (cons false (rep m [true, false] (w0 Y)))) =
      some ⟨movers ((n + 2) :: (rest ++ [A + 6 * k + m + 6])) Y, blank, .E⟩ := by
  have h1 := walkm k 1 (A + 1) (n + 1) rest hr (cons false (rep m [true, false] (w0 Y)))
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show A + 1 + 1 + 6 * k = A + 6 * k + 1 + 1 by omega,
    show A + 1 + 1 = A + 2 by omega, show n + 1 + 2 * k + 2 = n + 2 * k + 3 by omega,
    show (1 : Nat) = 0 + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k + 1) 0 (n + 1) rest hr (cons false (rep m [true, false] (w0 Y)))
  rw [show n + 1 + 1 = n + 2 by omega, unnest_merge0,
    show A + 6 * k + 1 + 4 + m + 1 = A + 6 * k + m + 6 by omega] at h2
  exact ⟨_, steps_seq trans h1 h2⟩

end H71372
'''


def main(path):
    gens = [prove(m, nm, s, e, count_first=True)[0] for nm, s, e in SEGS]
    text = """import Nest

/-!
# The rebuild's un-nesting

Generated by `py/gen_unnest.py` (`python3 py/gen_unnest.py lean/Unnest.lean`); do not edit by hand.

After a nesting (`Nest.lean`) the old transfer stays frozen below the new level, as `rep r [true, false] (cons bit
(rep m [true, false] (w0 Y)))`: its run `r`, its Q (`bit`) and the old left block's top gap `m`. When the new level
copies its last gap, the gap below it is the frozen run. `copy_even_any` and `copy_odd_any` are the copy theorems
with any tape below the next gap, so the last copy of a level ends at the transfer start on the frozen run:
`Cfgm false r 4 .. (cons bit ..)` (S1) or `Cfgm false (r - 1) 3 .. (cons bit ..)` (S0).

The frozen run is then copied like a gap, with `A + 2` the start's run (4 in S1, 3 in S0), and its end depends on the
parity of what `walkm` leaves and on the frozen bit:

* even (`unnest_own1`, `unnest_own0`): the run becomes a gap of its own at the far end of the right block,
  `A + 6k + 2` (that is `3r + 4` from S1, `3r` from S0), and the old transfer goes on, in S2 on `M[m ..]` after a
  frozen `1` and in S0 on `M[m + 1 ..]` after a frozen `0`;
* odd (`unnest_join1`, `unnest_join0`): the run, Q, the frozen bit and the old left block's top gap `m` become one gap
  at the far end of the right block (`m + 3r + 7` or `m + 3r + 3` after a `1`, `m + 3r + 5` or `m + 3r + 1` after a
  `0`, from S1 or S0), followed by the old left block's other movers: the two levels are one block.

These are the README's un-nesting rule. Traced on a direct simulation of `M[7 ..] 0 4 M[40]` over a frozen `1`, run
and `m = 13`: run 25 gives `M[11 ..] 0 2 M[5, 29, 75]`, run 24 gives one block `M[6, 29, 88, 6 ..]`.
-/

set_option linter.unusedSimpArgs false

namespace H71372
open TM

""" + '\n'.join(gens) + BODY
    with open(path, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main(sys.argv[1])
