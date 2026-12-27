import NoBreakB
import P121862.watch.Far

/-!
# A long run without a halt

`runs_of_far`: when the fast engine for the list program (`Far.lean`, written by hand in the folder of
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) reports `N` steps from the first right turn of this machine's
watched twin,
this machine does not halt within `N` steps from blank tape.  `blank_runs_1e12` applies it by compiled evaluation
(`native_decide`); `LongRun15.lean` goes to `10^15`.  Checked by
`python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD`.
-/

namespace H121862

open TM

/-- **No break while the watched twin runs.**  If the watched twin makes `N + 2` steps, this machine makes `N`. -/
theorem runs_of_watchedB {N : Nat} {z : H75625W.Config} (h : H75625W.steps (N + 2) (blankCfg .B) = some z) :
    ∃ c, steps N (blankCfg .B) = some c := by
  rcases sim_or_breakB N with ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ | ⟨n, hn, c, d, hr, hs, hb⟩
  · rw [show m = N + (m - N) by omega] at hc
    exact steps_le trans hc
  · exfalso
    have def_all : ∀ m, m ≤ N + 2 → ∃ x, H75625W.steps m (blankCfg .B) = some x := by
      intro m hm
      rw [show N + 2 = m + (N + 2 - m) by omega] at h
      exact steps_le H75625W.trans h
    obtain ⟨x, hx⟩ := def_all n (by omega)
    have hd : wcfg x = d := by
      have := wsteps n hx
      rw [wcfg_initB, hr.1] at this
      exact (Option.some.inj this).symm
    obtain ⟨y, hy⟩ := def_all (n + 2) (by omega)
    have h2 : H75625W.steps 2 x = some y := by
      have := steps_add H75625W.trans n 2 (blankCfg .B)
      simp only [H75625W.steps] at hy hx
      rw [hy, hx] at this
      simpa using this.symm
    obtain ⟨l, r, s⟩ := x
    subst hd
    obtain ⟨hB, h01⟩ := hb
    cases s <;> simp [wcfg, wst] at hB
    simp only [wcfg] at h01
    cases h0 : r 0 <;> cases h1 : r 1 <;> simp_all [H75625W.steps, TM.steps, TM.step, H75625W.trans, tail]

end H121862

namespace H126123

open TM

theorem runs_of_far {ks : List Nat} {N f : Nat} (h : H75625W.far ks N f (.EO 5 4 true) 0 = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := H75625W.far_steps h
  have h1 : H75625W.steps (27 + N) (blankCfg .B) = some c := steps_seq H75625W.trans H121862.watched_start hc
  rw [show 27 + N = (N + 2) + 25 by omega] at h1
  obtain ⟨z, hz⟩ := steps_le H75625W.trans h1
  obtain ⟨d, hd⟩ := H121862.runs_of_watchedB hz
  have e := map_steps N (blankCfg .B)
  have hb : renameCfg φt (blankCfg .B : H121862.Config) = init := rfl
  rw [hb, hd] at e
  exact ⟨_, e⟩

/-- The first `10^12` steps, about half a minute. -/
theorem blank_runs_1e12 : ∃ c, steps (10 ^ 12) init = some c :=
  runs_of_far (ks := [11, 8, 6]) (f := 10 ^ 9) (by native_decide)

end H126123
