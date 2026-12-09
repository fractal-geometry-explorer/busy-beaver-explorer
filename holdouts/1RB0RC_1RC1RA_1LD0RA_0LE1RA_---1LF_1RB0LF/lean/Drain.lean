import Macro

/-!
# 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF: the drain phase, iterated

`cfgD n x y z R` is the tape at the moment F starts crossing the middle leftward: blank, the left end `Lend`, n+5
dense blocks, the head, the junction `wJ`, then three counters of b's: X = 2x+8, Y = 2y+3, Z = 2z+2 (written as
pairs `wB` = `101101`), separated by `wS` = `001010000`, then `00` and any tape `R`.  `drain10_cfg` restates
`drain10` (ten rounds) between two such configurations; `drain_iter` chains it k times: the first counter feeds the
next two, three b's lost for two gained by each per five rounds, as long as it lasts.
-/

set_option maxRecDepth 100000

namespace H21851

open TM

/-- Two b's, in the phase the counters are written in. -/
abbrev wB : List Bool := [true, false, true, true, false, true]
/-- The separator between counters. -/
abbrev wS : List Bool := [false, false, true, false, true, false, false, false, false]
/-- The junction between the middle and the first counter (one of its five forms). -/
abbrev wJ : List Bool := [true, false, false, true, false, true, false, false, false, false]

/-- The drain-phase configuration (see the module comment). -/
def cfgD (n x y z : Nat) (R : Tape) : Config :=
  ⟨rep (n + 5) wD Lend,
   app wJ (rep (x + 4) wB (app wS (rep (y + 1) wB (app [true, false, true]
     (app wS (rep (z + 1) wB (app [false, false] R))))))), .F⟩

theorem b_rotate (m : Nat) (s : Tape) :
    app [true, false, true] (rep m wB s) = rep m wB (app [true, false, true] s) :=
  rep_rotate m [true, false, true] wB wB rfl s

/-- Ten rounds of the drain phase, between two drain-phase configurations. -/
theorem drain10_cfg (n x y z : Nat) (R : Tape) :
    steps (720 * n + 288 * (x + 3) + 144 * y + 21782) (cfgD n (x + 3) y z R) =
      some (cfgD (n + 14) x (y + 2) (z + 2) R) := by
  have h := drain10 n (x + 3) y z R
  have hl : rep (n + 14 + 5) wD Lend = rep 5 wD (rep (n + 5) wD (rep 9 wD Lend)) := by
    rw [← rep_add, ← rep_add]
    exact congrArg (fun k => rep k wD Lend) (by omega)
  have hy : ∀ s : Tape, rep (y + 2 + 1) wB (app [true, false, true] s) =
      app wB (app wB (app [true, false, true] (rep (y + 1) wB s))) := by
    intro s
    rw [b_rotate]
    rfl
  have hz : ∀ s : Tape, rep (z + 2 + 1) wB s = app wB (app wB (rep (z + 1) wB s)) := fun _ => rfl
  have hx : x + 3 + 4 = x + 7 := rfl
  unfold cfgD
  rw [hl, hy, hz]
  exact h

/-- The drain phase iterated: k times ten rounds, as long as the first counter lasts. -/
theorem drain_iter (k n x y z : Nat) (R : Tape) :
    ∃ s, steps s (cfgD n (x + 3 * k) y z R) = some (cfgD (n + 14 * k) x (y + 2 * k) (z + 2 * k) R) := by
  induction k generalizing n x y z with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih n (x + 3) y z
    have e1 : x + 3 + 3 * k = x + 3 * (k + 1) := by omega
    rw [e1] at hs
    have h2 := drain10_cfg (n + 14 * k) x (y + 2 * k) (z + 2 * k) R
    have h3 := steps_seq trans hs h2
    have e2 : n + 14 * k + 14 = n + 14 * (k + 1) := by omega
    have e3 : y + 2 * k + 2 = y + 2 * (k + 1) := by omega
    have e4 : z + 2 * k + 2 = z + 2 * (k + 1) := by omega
    rw [e2, e3, e4] at h3
    exact ⟨_, h3⟩

end H21851
