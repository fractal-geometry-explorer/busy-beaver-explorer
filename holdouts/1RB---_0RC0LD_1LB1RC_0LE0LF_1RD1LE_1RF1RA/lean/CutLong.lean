import CutRun

/-!
# 1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA: no halt in the first 10^28 steps

The run of cuts of `CutRun.lean`, from frame 444 of the block map: `cuts` cuts, evaluated by compiled code (`native_decide`,
trusts Lean's compiler).  `check_long.sh`, a few minutes.
-/

namespace H15414

open TM

/-- Frame 444 of the block map. -/
theorem frame_444 : iterF next 444 start = some (.E [] (10 :: 0 :: 23 :: 7 :: 5 :: [])) := by decide +kernel

/-- From any run of `go` that ends well, a run of the machine from blank tape. -/
theorem long_of_go {target n : Nat} (h : go target n [] 10 23 [7, 5] 0 = true) (N : Nat) (hN : N ≤ 3 * 2 ^ 40 * target) :
    ∃ c, steps N init = some c := by
  obtain ⟨s, c, hs, e⟩ := go_sound target n [] 10 23 [7, 5] 0 h
  obtain ⟨u, _, f⟩ := reach_iter 444 frame_444
  have g := steps_seq H15414.trans (steps_seq H15414.trans init_start f) e
  obtain ⟨d, hd⟩ : ∃ d, 1 + u + s = N + d := ⟨1 + u + s - N, by omega⟩
  rw [hd] at g
  exact steps_le H15414.trans g

set_option maxHeartbeats 0 in
theorem cuts : go 3100000000000000 8000000000 [] 10 23 [7, 5] 0 = true := by native_decide

/-- **No halt in the first 10^28 steps from blank tape.** -/
theorem long_run (N : Nat) (h : N ≤ 10 ^ 28) : ∃ c, steps N init = some c :=
  long_of_go cuts N (Nat.le_trans h (by decide))

end H15414

#print axioms H15414.long_run
