import NoBreakF
import P121862.watch.Far

/-!
# A long run without a halt

`runs_of_far`: when the fast engine for the list program (`Far.lean`, written by hand in the folder of
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) reports `N` steps from the first right turn of this machine's
watched twin after the restart at step 26,845,278,
this machine does not halt within `N` steps from blank tape.  `blank_runs_1e12` applies it by compiled evaluation
(`native_decide`); `LongRun15.lean` goes to `10^15`.  Checked by
`python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`.
-/

namespace H121862

open TM

/-- **No break while the watched twin runs.**  If the watched twin makes `N + 2` steps, this machine makes `N`. -/
theorem runs_of_watchedL {N : Nat} {z : H75625W.Config} (h : H75625W.steps (N + 2) (H75625W.cfg a0) = some z) :
    ∃ c, steps N c0 = some c := by
  rcases sim_or_breakL N with ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ | ⟨n, hn, c, d, hr, hs, hb⟩
  · rw [show m = N + (m - N) by omega] at hc
    exact steps_le trans hc
  · exfalso
    have def_all : ∀ m, m ≤ N + 2 → ∃ x, H75625W.steps m (H75625W.cfg a0) = some x := by
      intro m hm
      rw [show N + 2 = m + (N + 2 - m) by omega] at h
      exact steps_le H75625W.trans h
    obtain ⟨x, hx⟩ := def_all n (by omega)
    have hd : wcfg x = d := by
      have := wsteps n hx
      rw [wcfg_a0, hr.1] at this
      exact (Option.some.inj this).symm
    obtain ⟨y, hy⟩ := def_all (n + 2) (by omega)
    have h2 : H75625W.steps 2 x = some y := by
      have := steps_add H75625W.trans n 2 (H75625W.cfg a0)
      simp only [H75625W.steps] at hy hx
      rw [hy, hx] at this
      simpa using this.symm
    obtain ⟨l, r, s⟩ := x
    subst hd
    obtain ⟨hB, h01⟩ := hb
    cases s <;> simp [wcfg, wst] at hB
    simp only [wcfg] at h01
    cases h0 : r 0 <;> cases h1 : r 1 <;> simp_all [H75625W.steps, TM.steps, TM.step, H75625W.trans, tail]

theorem bits_up : ∀ n x : Nat, bits x n = H75625W.up x n := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp only [bits, H75625W.up, ih]

theorem a0_up : H75625W.toAS (.EO restartWord 3978 false) = a0 := by
  unfold a0; rw [bits_up]; rfl

end H121862

namespace H155803

open TM

theorem runs_of_far {ks : List Nat} {N f : Nat}
    (h : H75625W.far ks (N + 2) f (.EO H121862.restartWord 3978 false) 0 = true) : ∃ c, steps N init = some c := by
  obtain ⟨z, hz⟩ := H75625W.far_steps h
  rw [H121862.a0_up] at hz
  obtain ⟨c, hc⟩ := H121862.runs_of_watchedL hz
  have h1 : H121862.steps (26845278 + N) (blankCfg .F) = some c := steps_seq H121862.trans H121862.start hc
  rw [Nat.add_comm] at h1
  obtain ⟨d, hd⟩ := steps_le H121862.trans h1
  have e := map_steps N (blankCfg .F)
  have hb : renameCfg φt (blankCfg .F : H121862.Config) = init := rfl
  rw [hb, show H121862.steps N (blankCfg .F) = some d from hd] at e
  exact ⟨_, e⟩

/-- The first `10^12` steps, about half a minute. -/
theorem blank_runs_1e12 : ∃ c, steps (10 ^ 12) init = some c :=
  runs_of_far (ks := [11, 8, 6]) (f := 10 ^ 9) (by native_decide)

end H155803
