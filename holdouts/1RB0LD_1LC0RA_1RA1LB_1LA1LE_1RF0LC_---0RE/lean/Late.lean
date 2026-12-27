import Closed
import Iff
import TM.PowSieve

/-!
# 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE: a halt would come late

The machine halts exactly when its orbit, from 4 under `n -> 3n + 3k + 14 - 10·2^k`, lands on a threshold
`h t = 5·2^t - t - 6`.  `TM.PowSieve` walks back from each threshold by remainders and finds that no orbit from a small
start can land on `h t` for `t` in a long range.  So a halt needs a larger `t`, and a tape with more than `2^t` cells.

* `halt_late`: if the thresholds up to level `T` are clear, a halt comes after a tape with more than `4·2^T` cells;
* `runs_past`: then the machine runs for `2^T` steps without halting;
* `no_halt_20000`: so there is no halt in the first `2^20000` steps (more than 10^6020), checked by the kernel.
  `Long.lean` has `T = 10^10`, with compiled code.
-/

namespace H50372

open TM TM.PowSieve

theorem orbit_snoc : ∀ i a n t n' t', orbit i a = some (n, t) → pstep n = .go n' t' →
    orbit (i + 1) a = some (n', t + t')
  | 0, a, n, t, n', t', h, hp => by
    simp only [orbit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [orbit, hp]
  | i + 1, a, n, t, n', t', h, hp => by
    unfold orbit at h ⊢
    cases e : pstep a with
    | halt _ => rw [e] at h; cases h
    | unknown => rw [e] at h; cases h
    | go m t₁ =>
      rw [e] at h
      simp only at h ⊢
      cases e₂ : orbit i m with
      | none => rw [e₂] at h; cases h
      | some p =>
        obtain ⟨q, u⟩ := p
        rw [e₂] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [orbit_snoc i m q u n' t' e₂ hp]
        simp [Nat.add_assoc]

/-- The number after `i` rounds. -/
def orb (i : Nat) : Option Nat := (orbit i 4).map (·.1)

theorem orb_step (i n k : Nat) (h : orb i = some n) (hn : 0 < n) (h₁ : 5 * 2 ^ k < n + k + 6) (h₂ : n + k + 7 < 10 * 2 ^ k) :
    orb (i + 1) = some (3 * n + 3 * k + 14 - 10 * 2 ^ k) := by
  unfold orb at h ⊢
  cases e : orbit i 4 with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨q, t⟩ := p
    rw [e] at h; cases h
    simp only at hn h₁ h₂ ⊢
    obtain ⟨t', ht⟩ := pstep_closed k q (by unfold H50372.h; omega) (by unfold H50372.h; rw [(pow_facts k).2]; omega)
    rw [orbit_snoc i 4 q t _ t' e ht]; rfl

theorem rep_pair (a b : Bool) (S : Tape) : ∀ n i, rep n [a, b] S (2 * n + i) = S i
  | 0, i => by rw [show 2 * 0 + i = i by omega]; rfl
  | n + 1, i => by
    rw [show 2 * (n + 1) + i = 2 * n + i + 1 + 1 by omega]; exact rep_pair a b S n i

/-- **A halt comes late**: it needs a landing on a threshold `h t` with `T ≤ t`, so a tape with more than `4·2^T`
cells before it. -/
theorem halt_late {T : Nat} (hT : T ≤ 10 ^ 16) (h10 : 10 ≤ T) (hc : Clear 600 T) (hh : HaltsFromBlank) :
    ∃ m c n, steps m init = some c ∧ 4 * 2 ^ T < n ∧ n ≤ m := by
  obtain ⟨j, hj⟩ := halts_iff.1 hh
  obtain ⟨i, t, y, ht, hit, hy⟩ := landing (orb := orb) (a := 4) (k := 1) (f := 3000) (j := j) rfl orb_step (by decide)
    (by decide) (by decide) (by decide +kernel) hT hc (by unfold orb; rw [hj]; rfl)
  have hb := hit.big (by omega)
  have hp : 2 ^ T ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  unfold orb at hy
  cases e : orbit i 4 with
  | none => rw [e] at hy; cases hy
  | some p =>
    obtain ⟨q, u⟩ := p
    rw [e] at hy; cases hy
    simp only at hb
    have hs := steps_seq trans init_P4 (orbit_sound i 4 q u e)
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    have h1 : (P (n + 1)).l (2 * n + 1) = true := by
      show rep (n + 1) [false, true] blank (2 * n + 1) = true
      rw [← rep_app_comm, rep_pair]; rfl
    exact ⟨_, _, n + 1, hs, by omega, by have := time_ge hs (.inl h1); omega⟩

theorem runs_past {T : Nat} (hT : T ≤ 10 ^ 16) (h10 : 10 ≤ T) (hc : Clear 600 T) :
    ∀ s, s ≤ 2 ^ T → ∃ c, steps s init = some c :=
  runs_to fun hh => by
    obtain ⟨m, c, n, hm, hn, hw⟩ := halt_late hT h10 hc hh
    exact ⟨m, c, by omega, hm⟩

/-- **No halt in the first `2^20000` steps**, checked by the kernel. -/
theorem no_halt_20000 : ∀ s, s ≤ 2 ^ 20000 → ∃ c, steps s init = some c :=
  runs_past (T := 20000) (by omega) (by omega) clear_20000

end H50372
