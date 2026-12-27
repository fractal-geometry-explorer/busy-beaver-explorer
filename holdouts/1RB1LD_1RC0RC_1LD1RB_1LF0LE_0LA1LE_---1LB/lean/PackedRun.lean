import ZoneCascade
import PackedWindow

/-!
# 1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB: no halt in the first 2.7e+55 steps, by packed windows

The method of `WindowRun.lean` on packed streams (`PackedWindow.lean`): at zone step 3000000 the first 184 cells of the
word are run through a whole period each, eight at a time, and the stream they let through is then fed 8 times to
the rest of the word.  Nothing leaves the word, so there is no halt and no reset in the next `3 * 2 ^ 90` sweeps.

Not part of `check.sh`: it takes about 11 minutes and 7 GB of memory with compiled code.  From the repository root:
`tools/lean/check_native.sh holdouts/1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB/lean "Machine.lean Blank.lean Rules.lean Sweep.lean Reduce.lean Xor.lean
Bits.lean Zone.lean Cascade.lean ZoneCascade.lean Window.lean PackedWindow.lean" PackedRun.lean`.
-/

namespace H117020

open TM hiding run
open XS

/-- What compiled evaluation checks at zone step 3000000. -/
def pgood : Option (Nat × Nat × List Bool × List Bool) → Bool
  | some (_, n, Z, []) => decide (2 ^ 90 ≤ packed n 23 12 8 Z)
  | _ => false

theorem packed_runs : pgood (H117020.crun 3000000 (3, 0, [false], [])) = true := by native_decide

/-- While nothing leaves the word, every sweep takes at least `4 n` steps (as in `WindowRun.lean`, whose own check is
slow without compiled code). -/
theorem corb_quiet_time {j t n : Nat} {Z : List Bool} (hj : corb j = some (t, n, Z, [])) :
    ∀ k, (run Z (evs n k)).2 = [] →
      ∃ t', corb (j + k) = some (t', n + k, (run Z (evs n k)).1, []) ∧ t + 4 * (n * k) + 2 * (k * k) ≤ t' + 2 * k
  | 0, _ => ⟨t, by simpa [evs, run] using hj, by omega⟩
  | k + 1, h => by
    rw [evs_add, run_append] at h
    have h1 := (List.append_eq_nil_iff.mp h).1
    have h2 := (List.append_eq_nil_iff.mp h).2
    obtain ⟨t', ht', hle⟩ := corb_quiet_time hj k h1
    have e1 : evs (n + k) 1 = [.P (pat (n + k))] := rfl
    rw [e1] at h2
    have hn := feed_none_of_run _ _ h2
    obtain ⟨d, hd⟩ := swr_feed_ok (pat (n + k)) _ hn
    refine ⟨t' + (4 * (n + k + d) + 12), ?_, ?_⟩
    · rw [show j + (k + 1) = (j + k) + 1 by omega]
      show (match corb (j + k) with
        | none => none
        | some (t, n, Z, r) => _) = _
      rw [ht']
      simp only [cstep, hd, evs_add, run_append, e1, run_one, show n + (k + 1) = n + k + 1 by omega]
    · have a1 : n * (k + 1) = n * k + n := Nat.mul_succ n k
      have a2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      rw [a1, a2]; omega

/-- **No halt in the first 27000000000000000000000000000000000000000000000000000000 steps from blank tape.** -/
theorem blank_runs_packed : ∃ c, steps 27000000000000000000000000000000000000000000000000000000 init = some c := by
  have hz := packed_runs
  rw [← corb_eq_crun] at hz
  cases hc : corb 3000000 with
  | none => rw [hc] at hz; cases hz
  | some p =>
    obtain ⟨t, n, Z, r⟩ := p
    cases r with
    | cons _ _ => rw [hc] at hz; cases hz
    | nil =>
      rw [hc] at hz
      have hw : 2 ^ 90 ≤ packed n 23 12 8 Z := by simpa only [pgood, decide_eq_true_eq] using hz
      have hK : 3713820117856140824697372672 = 3 * 2 ^ 90 := by decide +kernel
      have hq := packed_quiet n 23 12 8 Z 3713820117856140824697372672 (Nat.le_trans (Nat.le_of_eq hK) (Nat.mul_le_mul_left 3 hw))
      obtain ⟨t', ht', hle⟩ := corb_quiet_time hc _ hq
      have hs := (corb_sound _ _ _ _ _ ht').1
      have hbig : 27000000000000000000000000000000000000000000000000000000 ≤ t' := by omega
      rw [show t' = 27000000000000000000000000000000000000000000000000000000 + (t' - 27000000000000000000000000000000000000000000000000000000) by omega] at hs
      exact steps_le trans hs

end H117020
