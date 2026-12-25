import ZoneCascade
import Window
import Sibling

/-!
# 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB: no halt in the first 2 · 10^37 steps

This machine is the table of 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA in a mirror, started in state E, and is at the
turn configuration `RT [true] []` after five steps (`Sibling.lean`).  The zone orbit (`Zone.lean`) and the windows of
the cascade (`Window.lean`) hold from every turn configuration, so they apply here from the state `(n, Z) = (1, [])`.

* `zone_sound`: a run of the zone orbit from any turn configuration is a run of the machine;
* `quiet_steps`: while nothing leaves the word, `k` sweeps take at least `4 n k + 2 k² - 2 k` steps;
* `sib_window` (compiled evaluation): after 10,000 steps of the zone orbit, cut after 129 cells, the window has 60
  doublings and nothing leaves the word;
* `H148224.steps_eq`: the two tables run in step, tape mirrored, for every number of steps;
* `H148224.blank_runs_window`: **no halt in the first 2 · 10^37 steps from blank tape**.
-/

namespace H50378

open TM hiding run
open XS

/-- A run of the zone orbit is a run of the machine, from any configuration that is at a turn. -/
theorem zone_sound {c0 : Cfg St} : ∀ (k t n : Nat) (Z r : List Bool) (t' n' : Nat) (Z' r' : List Bool),
    steps t c0 = some (RT (blkFrom 1 n ++ Z) r) → H50378.crun k (t, n, Z, r) = some (t', n', Z', r') →
    steps t' c0 = some (RT (blkFrom 1 n' ++ Z') r')
  | 0, t, n, Z, r, t', n', Z', r', h0, h => by
    simp only [H50378.crun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact h0
  | k + 1, t, n, Z, r, t', n', Z', r', h0, h => by
    simp only [H50378.crun] at h
    cases hc : cstep n Z r with
    | none => rw [hc] at h; cases h
    | some q =>
      obtain ⟨k1, n1, Z1, r1⟩ := q
      rw [hc] at h
      exact zone_sound k _ _ _ _ _ _ _ _ (steps_seq trans h0 (cstep_sound hc).1) h

/-- While nothing leaves the word the machine runs on, and every sweep takes at least `4 n` steps. -/
theorem quiet_steps {c0 : Cfg St} {t n : Nat} {Z : List Bool} (h0 : steps t c0 = some (RT (blkFrom 1 n ++ Z) [])) :
    ∀ k, (run Z (evs n k)).2 = [] →
      ∃ t', steps t' c0 = some (RT (blkFrom 1 (n + k) ++ (run Z (evs n k)).1) []) ∧
        t + 4 * (n * k) + 2 * (k * k) ≤ t' + 2 * k
  | 0, _ => ⟨t, by simpa [evs, run] using h0, by omega⟩
  | k + 1, h => by
    rw [evs_add, run_append] at h
    have h1 := (List.append_eq_nil_iff.mp h).1
    have h2 := (List.append_eq_nil_iff.mp h).2
    obtain ⟨t', ht', hle⟩ := quiet_steps h0 k h1
    have e1 : evs (n + k) 1 = [.P (pat (n + k))] := rfl
    rw [e1] at h2
    obtain ⟨d, hd⟩ := swr_feed_ok (pat (n + k)) _ (feed_none_of_run _ _ h2)
    have hc : cstep (n + k) (run Z (evs n k)).1 [] =
        some (4 * (n + k + d) + 12, n + (k + 1), (run Z (evs n (k + 1))).1, []) := by
      simp only [cstep, hd, evs_add, run_append, e1, run_one, show n + (k + 1) = n + k + 1 by omega]
    refine ⟨_, steps_seq trans ht' (cstep_sound hc).1, ?_⟩
    have a1 : n * (k + 1) = n * k + n := Nat.mul_succ n k
    have a2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    rw [a1, a2]; omega

/-- What compiled evaluation checks after 10,000 steps of the zone orbit. -/
def sibGood : Option (Nat × Nat × List Bool × List Bool) → Bool
  | some (_, n, Z, []) => windowCheck n 129 60 Z
  | _ => false

theorem sib_window : sibGood (H50378.crun 10000 (5, 1, [], [])) = true := by native_decide

theorem fromE_runs : ∃ c, steps 20000000000000000000000000000000000000 (blankCfg .E) = some c := by
  have hz := sib_window
  cases hc : H50378.crun 10000 (5, 1, [], []) with
  | none => rw [hc] at hz; simp [sibGood] at hz
  | some p =>
    obtain ⟨t, n, Z, r⟩ := p
    cases r with
    | cons _ _ => rw [hc] at hz; simp [sibGood] at hz
    | nil =>
      rw [hc] at hz
      have hs := zone_sound 10000 5 1 [] [] t n Z [] fromE_RT hc
      obtain ⟨t', ht', hle⟩ := quiet_steps hs _ (window_of_check hz (3 * 2 ^ 60) (Nat.le_refl _))
      have hbig : 20000000000000000000000000000000000000 ≤ t' := by
        have e1 : 3 * 2 ^ 60 = 3458764513820540928 := rfl
        have e2 : 3458764513820540928 * 3458764513820540928 = 11963051962064242856134263542523101184 := rfl
        rw [e1, e2] at hle
        omega
      rw [show t' = 20000000000000000000000000000000000000 + (t' - 20000000000000000000000000000000000000) by omega] at ht'
      exact steps_le trans ht'

end H50378

namespace H148224

open TM

/-- The two tables run in step: this machine is the other one in a mirror, the states renamed by `f`. -/
theorem steps_eq (n : Nat) (c : Cfg St) :
    steps H50378.trans n (mirrorCfg f c) = (steps trans n c).map (mirrorCfg f) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, step_mirrorCfg trans H50378.trans f hδ c]
    cases step trans c with
    | none => rfl
    | some c' => exact ih c'

/-- **No halt in the first 2 · 10^37 steps from blank tape.** -/
theorem blank_runs_window : ∃ c, steps trans 20000000000000000000000000000000000000 (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := H50378.fromE_runs
  replace hc : steps H50378.trans 20000000000000000000000000000000000000 (blankCfg .E) = some c := hc
  have h := steps_eq 20000000000000000000000000000000000000 (blankCfg .A)
  rw [show mirrorCfg f (blankCfg .A) = blankCfg (f .A) from mirrorCfg_blank f .A, show f .A = .E from rfl, hc] at h
  cases hs : steps trans 20000000000000000000000000000000000000 (blankCfg .A) with
  | none => rw [hs] at h; cases h
  | some c' => exact ⟨c', rfl⟩

end H148224

#print axioms H50378.quiet_steps
#print axioms H148224.steps_eq
#print axioms H148224.blank_runs_window
