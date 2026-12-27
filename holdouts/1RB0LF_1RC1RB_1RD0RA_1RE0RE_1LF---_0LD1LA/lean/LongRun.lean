import NoBreakE
import P58953.watch.Far

/-!
# A long run without a halt

`runs_of_far`: when the fast engine for the list program (`Far.lean`, written by hand in the folder of
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) reports `N` steps from the first right turn of this machine's
watched partner,
this machine does not halt within `N` steps from blank tape.  `blank_runs_1e12` applies it by compiled evaluation
(`native_decide`); `LongRun15.lean` goes to `10^15`.  Checked by
`python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`.
-/

namespace H139893

open TM

/-- **No break while the watched twin runs.**  If the watched twin makes `N + 2` steps, this machine makes `N`. -/
theorem runs_of_watched {N : Nat} {z : H58953W.Config} (h : H58953W.steps (N + 2) H58953W.init = some z) :
    ∃ c, steps N init = some c := by
  rcases sim_or_break N with ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ | ⟨n, hn, c, d, hr, hs, hb⟩
  · rw [show m = N + (m - N) by omega] at hc
    exact steps_le trans hc
  · exfalso
    have def_all : ∀ m, m ≤ N + 2 → ∃ x, H58953W.steps m H58953W.init = some x := by
      intro m hm
      rw [show N + 2 = m + (N + 2 - m) by omega] at h
      exact steps_le H58953W.trans h
    obtain ⟨x, hx⟩ := def_all n (by omega)
    have hd : wcfg x = d := by
      have := wsteps n hx
      rw [wcfg_init, hr.1] at this
      exact (Option.some.inj this).symm
    obtain ⟨y, hy⟩ := def_all (n + 2) (by omega)
    have h2 : H58953W.steps 2 x = some y := by
      have := steps_add H58953W.trans n 2 H58953W.init
      simp only [H58953W.steps] at hy hx
      rw [hy, hx] at this
      simpa using this.symm
    obtain ⟨l, r, s⟩ := x
    subst hd
    obtain ⟨hB, h01⟩ := hb
    cases s <;> simp [wcfg, wst] at hB
    simp only [wcfg] at h01
    cases h0 : r 0 <;> cases h1 : r 1 <;> simp_all [H58953W.steps, TM.steps, TM.step, H58953W.trans, tail]

theorem runs_of_far {ks : List Nat} {N f : Nat} (h : H58953W.far ks N f (.EO 5 6 true) 0 = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := H58953W.far_steps h
  have h1 : H58953W.steps (48 + N) H58953W.init = some c := steps_seq H58953W.trans H58953W.start hc
  rw [show 48 + N = (N + 2) + 46 by omega] at h1
  obtain ⟨z, hz⟩ := steps_le H58953W.trans h1
  exact runs_of_watched hz

/-- The first `10^12` steps, about half a minute. -/
theorem blank_runs_1e12 : ∃ c, steps (10 ^ 12) init = some c :=
  runs_of_far (ks := [11, 8, 6]) (f := 10 ^ 9) (by native_decide)

end H139893
