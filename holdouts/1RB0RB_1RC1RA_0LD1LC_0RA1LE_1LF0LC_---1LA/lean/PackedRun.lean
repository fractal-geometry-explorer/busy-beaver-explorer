import ZoneCascade
import PackedWindow

/-!
# 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA: no halt in the first 2.8e+58 steps, by packed windows

The method of `WindowRun.lean` on packed streams (`PackedWindow.lean`): at zone step 3000000 the first 192 cells of the
word are run through a whole period each, eight at a time, and the stream they let through is then fed 16 times to
the rest of the word.  Nothing leaves the word, so there is no halt and no reset in the next `3 * 2 ^ 95` sweeps.

Not part of `check.sh`: it takes about 11 minutes and 5 GB of memory with compiled code.  From the repository root:
`tools/lean/check_native.sh holdouts/1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/lean "Machine.lean Blank.lean Rules.lean Sweep.lean Reduce.lean Xor.lean
Bits.lean Zone.lean Cascade.lean ZoneCascade.lean Window.lean PackedWindow.lean" PackedRun.lean`.
-/

namespace H25821

open TM hiding rep run
open XS

/-- What compiled evaluation checks at zone step 3000000. -/
def pgood : Option (Nat × CS) → Bool
  | some (_, .rt n Z) => decide (2 ^ 95 ≤ packed n 24 12 16 Z)
  | _ => false

theorem packed_runs : pgood (H25821.crun 3000000 (3, .rt 0 [])) = true := by native_decide

/-- While nothing leaves the word, every sweep takes at least `4 n` steps (as in `Shield.lean`, whose own check is
slow without compiled code). -/
theorem corb_quiet_time {j t n : Nat} {Z : List Bool} (hj : corb j = some (t, .rt n Z)) :
    ∀ k, (run Z (evs n k)).2 = [] →
      ∃ t', corb (j + k) = some (t', .rt (n + k) (run Z (evs n k)).1) ∧ t + 4 * (n * k) + 2 * (k * k) ≤ t' + 2 * k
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
    refine ⟨t' + (4 * (n + k + d) + 14), ?_, ?_⟩
    · rw [show j + (k + 1) = (j + k) + 1 by omega]
      show (match corb (j + k) with
        | none => none
        | some (t, s) => _) = _
      rw [ht']
      simp only [cstep, hd, evs_add, run_append, e1, run_one, show n + (k + 1) = n + k + 1 by omega]
    · have a1 : n * (k + 1) = n * k + n := Nat.mul_succ n k
      have a2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      rw [a1, a2]; omega

/-- **No halt in the first 28000000000000000000000000000000000000000000000000000000000 steps from blank tape.** -/
theorem blank_runs_packed : ∃ c, steps 28000000000000000000000000000000000000000000000000000000000 init = some c := by
  have hz := packed_runs
  rw [← corb_eq_crun] at hz
  cases hc : corb 3000000 with
  | none => rw [hc] at hz; cases hz
  | some p =>
    obtain ⟨t, s⟩ := p
    cases s with
    | raw _ => rw [hc] at hz; cases hz
    | rt n Z =>
      rw [hc] at hz
      have hw : 2 ^ 95 ≤ packed n 24 12 16 Z := by simpa only [pgood, decide_eq_true_eq] using hz
      have hK : 118842243771396506390315925504 = 3 * 2 ^ 95 := by decide +kernel
      have hq := packed_quiet n 24 12 16 Z 118842243771396506390315925504 (Nat.le_trans (Nat.le_of_eq hK) (Nat.mul_le_mul_left 3 hw))
      obtain ⟨t', ht', hle⟩ := corb_quiet_time hc _ hq
      have hs := (corb_sound _ _ _ ht').1
      have hbig : 28000000000000000000000000000000000000000000000000000000000 ≤ t' := by omega
      rw [show t' = 28000000000000000000000000000000000000000000000000000000000 + (t' - 28000000000000000000000000000000000000000000000000000000000) by omega] at hs
      exact steps_le trans hs

end H25821
