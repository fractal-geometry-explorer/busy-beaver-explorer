import Phases
import TM.HalvingWalk

/-!
# Few starts lead to a halt

The phase map `next` (`Phases.lean`) returns again and again to a phase `q m 0 t`.  From one such phase to the next it is
the walk of `TM/HalvingWalk.lean` with the numbers `par`, as long as there is no close call, that is, `t` is not 0 and `t - 2 m` is not one
of `-1, ..., 5` (`link`).  Without a close call the machine does not halt.

`few`: from `q c 0 t` with fixed `c` and `c + t + 4 < 2^m`, fewer than `(10 (m + 2 R) + 1)^(R + 1)` of the `t` lead to a close call, and
so to a possible halt, within `R + 1` rounds.  `runs`: from all others the machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H137865.Few

open TM TM.HalvingWalk

/-- The numbers of this machine. -/
def par : Par := ⟨4, 6, 0, 0, 2, 6, 0, 0, 2, 8, 0⟩

theorem ok : par.Ok := by constructor <;> decide

/-- The state on the tape. -/
def enc : Pt → Config
  | (_, m, t) => (Ph.q m 0 t).cfg

/-- At least one step. -/
def Goes (c d : Config) : Prop := ∃ n, 0 < n ∧ steps n c = some d

theorem Goes.seq {c d e : Config} (h : Goes c d) (h' : Goes d e) : Goes c e := by
  obtain ⟨n, p, h⟩ := h; obtain ⟨n', _, h'⟩ := h'; exact ⟨n + n', by omega, steps_seq _ h h'⟩

theorem go {p q : Ph} (h : next p = some q) : Goes p.cfg q.cfg := next_sound p q h

/-- `n` trips of a phase `q` at once. -/
theorem trips (k m t n : Nat) (h : n ≤ m) (h' : 2 * n + 1 ≤ t) (e : n = m ∨ t ≤ 2 * n + 2) (c : Config)
    (g : Goes (Ph.q (m - n) (k + 2 * n) (t - 2 * n)).cfg c) : Goes (Ph.q m k t).cfg c := by
  by_cases z : n = 0
  · subst z; exact g
  · refine Goes.seq (go ?_) g
    obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ i, t = i + 3 := ⟨t - 3, by omega⟩
    show some (Ph.q (m + 1 - min (m + 1) ((t + 2) / 2)) (k + 2 * min (m + 1) ((t + 2) / 2))
      (t + 3 - 2 * min (m + 1) ((t + 2) / 2))) = _
    rw [show min (m + 1) ((t + 2) / 2) = n by omega]

theorem link {x y : Pt} (e : turn par x = some y) : Goes (enc x) (enc y) := by
  obtain ⟨s, m, t⟩ := x
  rcases cases m t with h | ⟨h, h'⟩ | ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩
  · rw [turn_dbl par h] at e; cases e
    obtain ⟨i, rfl⟩ : ∃ i, t = 2 * m + 6 + i := ⟨t - (2 * m + 6), by omega⟩
    refine trips 0 m _ m (Nat.le_refl _) (by omega) (.inl rfl) _ ?_
    rw [show m - m = 0 by omega, show 2 * m + 6 + i - 2 * m = i + 6 by omega]
    have g : Goes (Ph.q 0 (0 + 2 * m) (i + 6)).cfg (Ph.q (0 + 2 * m + 4) 0 i).cfg := (go (q := .e (0 + 2 * m + 4) (i + 2)) rfl).seq (go rfl)
    have e : enc (0, 2 * m + par.a + par.z * s, i + 6 - par.b) = (Ph.q (0 + 2 * m + 4) 0 i).cfg := by
      simp only [enc, par]; congr 2 <;> omega
    rw [e]; exact g
  · rw [turn_close par h h'] at e; cases e
  · rw [turn_odd par h] at e; cases e
    obtain ⟨i, rfl⟩ : ∃ i, m = n + 2 + i := ⟨m - (n + 2), by omega⟩
    refine trips 0 (n + 2 + i) _ n (by omega) (by omega) (.inr (by omega)) _ ?_
    rw [show n + 2 + i - n = i + 2 by omega, show 2 * n + 1 - 2 * n = 1 by omega]
    have g : Goes (Ph.q (i + 2) (0 + 2 * n) 1).cfg (Ph.q (i) 0 (2 * (0 + 2 * n) + 6)).cfg := (go (q := .r (i + 2) (2 * (0 + 2 * n) + 5)) rfl).seq (go rfl)
    have e : enc (par.r₁, i + 2 - par.u₁, 4 * n + par.v₁ + par.w₁ * s) = (Ph.q (i) 0 (2 * (0 + 2 * n) + 6)).cfg := by
      simp only [enc, par]; congr 2 <;> omega
    rw [e]; exact g
  · rw [turn_even par h] at e; cases e
    obtain ⟨i, rfl⟩ : ∃ i, m = n + 2 + i := ⟨m - (n + 2), by omega⟩
    refine trips 0 (n + 2 + i) _ n (by omega) (by omega) (.inr (by omega)) _ ?_
    rw [show n + 2 + i - n = i + 2 by omega, show 2 * n + 2 - 2 * n = 2 by omega]
    have g : Goes (Ph.q (i + 2) (0 + 2 * n) 2).cfg (Ph.q (i) 0 (2 * (0 + 2 * n) + 8)).cfg := (go (q := .r (i + 2) (2 * (0 + 2 * n) + 7)) rfl).seq (go rfl)
    have e : enc (par.r₂, i + 2 - par.u₂, 4 * n + par.v₂ + par.w₂ * s) = (Ph.q (i) 0 (2 * (0 + 2 * n) + 8)).cfg := by
      simp only [enc, par]; congr 2 <;> omega
    rw [e]; exact g

/-- **Few starts halt.**  Of the `t` with `c + t + 4 < 2^m`, fewer than `(10 (m + 2 R) + 1)^(R + 1)` lead from `q c 0 t` to a close call within
`R + 1` rounds. -/
theorem few (c R m : Nat) : ∃ L : List Nat, L.length < (10 * (m + 2 * R) + 1) ^ (R + 1) ∧
    ∀ t, c + t + 4 < 2 ^ m → History.Stops (turn par) Dbl R (0, c, t) → t ∈ L := HalvingWalk.few ok c R m

/-- **All others run on.** -/
theorem runs (R c t : Nat) (h : ¬ History.Stops (turn par) Dbl R (0, c, t)) : ∃ n d, R ≤ n ∧ steps n (Ph.q c 0 t).cfg = some d :=
  HalvingWalk.runs (enc := enc) ok link R c t h

#print axioms few
#print axioms runs

end H137865.Few
