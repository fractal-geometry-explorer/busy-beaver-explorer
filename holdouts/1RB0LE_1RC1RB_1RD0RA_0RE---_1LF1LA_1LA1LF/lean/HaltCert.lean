import Start

/-!
# The halt, as two finite statements

`Start.lean` shows that the machine cannot halt while the list machine `astep` keeps running from the first right
turn.  This file is the other direction, for a run that ends: if `k` steps of the list machine lead from the first
right turn to a list state `S`, and the machine halts from the tape `cfg S`, then the machine halts from blank tape
(`halts_of_list_run`).  Nothing here is computed; the two hypotheses are what the computations establish
(`c/pv.cpp` and `c/jump.cpp` for the list run of 245,194,932 steps, `c/replay.cpp` and `c/halt.cpp` for the last
6,630,055,723 machine steps; see the README).
-/

namespace H58953
open TM

/-- A finite run of the list machine is a run of the machine, at least one step per list step. -/
theorem arun_steps_fin : ∀ (k : Nat) (a b : AS), arun k a = some b →
    ∃ m, k ≤ m ∧ steps m (cfg a) = some (cfg b)
  | 0, a, b, h => by
    simp only [arun, Option.some.injEq] at h
    subst h
    exact ⟨0, Nat.le_refl 0, rfl⟩
  | k + 1, a, b, h => by
    simp only [arun] at h
    cases hk : arun k a with
    | none => rw [hk] at h; cases h
    | some c =>
      rw [hk] at h
      have hc : astep c = some b := h
      obtain ⟨m, hm, hs⟩ := arun_steps_fin k a c hk
      obtain ⟨n, hn⟩ := astep_sim c b hc
      exact ⟨m + (n + 1), by omega, steps_seq trans hs hn⟩

/-- Halting passes back along a run. -/
theorem halts_of_steps {c c' : Config} {n : Nat} (h : steps n c = some c') (hh : Halts trans c') :
    Halts trans c := by
  obtain ⟨m, d, hd, hn⟩ := hh
  exact ⟨n + m, d, steps_seq trans h hd, hn⟩

/-- **The halt as two finite statements.**  If the list machine, started at the first right turn of the run from
blank tape, reaches the list state `S` after `k` steps, and the machine halts from the tape of `S`, then the machine
halts from blank tape. -/
theorem halts_of_list_run (k : Nat) (S : AS)
    (hrun : arun k (.EO [true, false, true, false, false, false] none true) = some S)
    (hhalt : Halts trans (cfg S)) : HaltsFromBlank := by
  obtain ⟨m, _, hs⟩ := arun_steps_fin k _ S hrun
  exact halts_of_steps (steps_seq trans start hs) hhalt

end H58953
