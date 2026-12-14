import WalkClosed
import WalkCover

/-!
# The converse: whenever the map's walk stops, the rebuild ends

`RB_complete`: if the closed map's walk over the digit pairs of N stops after i pairs, with 2 i + 2 ≤ |N| ≤ n + 1,
then the step-level rebuild `RB` ends (and by `RB_closed` it ends where the map says).  The proof follows the same
correspondence `Corr` as `WalkClosed.lean`; at every corresponding state some step applies (`cover_*` in
`WalkCover.lean`, written by `py/gen_cover.py`), using the partial-sum bound d < 2^(7 p + 4) that every step keeps
(`MapNext`).  `rebuild_complete` puts this together with `rebuild_closed`.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

/-- At every corresponding state where the walk goes on to stop at i, with the bounds, some step applies. -/
theorem cover_all (n : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (R : List Bool) (mode : Mode)
    (flag borrow : Bool) (p d i : Nat) (b : Bool) (δ : Nat) (hC : Corr n S h X lv vv R mode flag borrow p d)
    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + R.length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + R.length)
    (hw : walkAux (pairsOf R) mode flag borrow 0 p d = some (i, b, δ)) : stepW S h X lv vv ≠ none := by
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cover_a n lv vv X R p d D i b δ hT hX hl hD hd hn hi hw
  · exact cover_b n lv vv X p d D i b δ hT hl hD hd hn hi hw
  · cases h <;> cases borrow
    · exact cover_c00 n lv vv X flag p d D i b δ hT hl (by simpa using hD) hd hn hi hw
    · exact cover_c01 n lv vv X flag p d D i b δ hT hl (by simpa using hD) hd hn hi hw
    · exact cover_c10 n lv vv X flag p d D i b δ hT hl (by simpa using hD) hd hn hi hw
    · exact cover_c11 n lv vv X flag p d D i b δ hT hl (by simpa using hD) hd hn hi hw
  · cases h
    · exact cover_d0 n lv vv X flag p d D i b δ hT hl (by simpa using hD) hd hn hi hw
    · exact cover_d1 n lv vv X flag p d D i b δ hT hl (by simpa using hD) hd hn hi hw
  · exact cover_e n lv vv X R' flag p d D i b δ hT hX hl hD hd hn hi hw

/-- From a corresponding state where the walk stops at i, the step walk `W` ends, given enough fuel. -/
theorem W_complete (n i : Nat) (b : Bool) (δ L : Nat) :
    ∀ (fuel : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (R : List Bool) (mode : Mode)
      (flag borrow : Bool) (p d : Nat),
      Corr n S h X lv vv R mode flag borrow p d → walkAux (pairsOf R) mode flag borrow 0 p d = some (i, b, δ) →
      d < 2 ^ (7 * p + 4) → (p = 0 → d = 0) → 2 * p + R.length = L → L ≤ n + 1 → 2 * i + 2 ≤ L →
      R.length + 2 ≤ fuel → W fuel S h X lv vv ≠ none
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf => by omega
  | 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf => by omega
  | fuel + 2, S, h, X, lv, vv, R, mode, flag, borrow, p, d, hC, hw, hd, hd0, hL, hLn, hiL, hf => by
    have hst := cover_all n S h X lv vv R mode flag borrow p d i b δ hC hd (by omega) (by omega) hw
    obtain ⟨S1, rfl⟩ := corr_head hC
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hst
    simp only [W]
    rw [ho]
    dsimp only
    rcases stepW_corr n _ h X lv vv R mode flag borrow p d o hC ho with
      ⟨R', mode', flag', borrow', p', d', pre2, ⟨S0, hS0, hv1, hC'⟩, hwalk, hR, hlen, hlt, hbd⟩ |
      ⟨i', δ', pre2, hwalk, hS, hlv, hvv, hR, hlen, hlt⟩
    · rw [hS0]
      simp only [W]
      rw [stepW_tick S0 _ _ _ _ hv1]
      dsimp only
      have hRl : R.length = pre2.length + R'.length := by rw [hR, List.length_append]
      exact W_complete n i b δ L fuel (true :: S0) _ _ _ _ R' mode' flag' borrow' p' d' hC'
        (by rw [← hwalk]; exact hw) (hbd hd hd0) (by omega) (by omega) hLn hiL (by omega)
    · rw [hS]
      simp [W]

theorem walk_ones (t : Nat) (S : Mode) (flag : Bool) (k p d : Nat) :
    walkAux (pairsOf (rf t true)) S flag false k p d = none := by
  obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
  · rw [pairsOf_rf0, ← List.append_nil (rf r (true, true)), walkAux_skip11]; rfl
  · rw [← List.replicate_append_replicate, pairsOf_rf, walkAux_skip11]
    cases S <;> rfl

/-- **The converse.**  If the map's walk over the pairs of N stops after i pairs and 2 i + 2 ≤ |N| ≤ n + 1, the
step-level rebuild ends. -/
theorem RB_complete (h : Bool) (N : List Bool) (n : Nat) (hn : 1 ≤ n) (i : Nat) (b : Bool) (δ : Nat)
    (hw : walk h (pairsOf N) = some (i, b, δ)) (hL : N.length ≤ n + 1) (hi : 2 * i + 2 ≤ N.length) :
    RB (N.length + 3) h N n ≠ none := by
  have hp1 : 2 ≤ 2 ^ n := two_le_pow2 n hn
  have hp2 := pow_succ2 n
  cases h with
  | true =>
    obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_T N
    rcases hXr with rfl | ⟨Z, rfl⟩
    · rw [List.append_nil] at hw
      simp [walk, walk_ones] at hw
    unfold RB
    rw [show startW true (rf t true ++ false :: Z) n = some ([false], false, rf t false ++ true :: Z, n, 2 ^ n - 1) by
      simp only [startW, lead_rf true false Z (by decide) t]]
    dsimp only
    simp only [W]
    rw [stepW_tick _ _ _ _ _ (by omega)]
    dsimp only
    exact W_complete n i b δ _ _ _ _ _ _ _ (rf t true ++ false :: Z) .Q false false 0 0
      ⟨2, by omega, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, (inc_rf_true Z t).symm, by omega, by omega⟩⟩
      hw (by simp) (fun _ => rfl) (by omega) hL hi (by omega)
  | false =>
    rcases N with _ | ⟨x, X1⟩
    · simp at hi
    cases x
    · unfold RB
      simp only [startW]
      simp only [W]
      rw [stepW_tick _ _ _ _ _ (by omega)]
      dsimp only
      exact W_complete n i b δ _ _ _ _ _ _ _ (false :: X1) .O false false 0 0
        ⟨3, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, by simp⟩))⟩
        hw (by simp) (fun _ => rfl) rfl (by omega) (by omega) (by simp)
    · obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_T X1
      rcases hXr with rfl | ⟨Z, rfl⟩
      · rw [List.append_nil, ← List.replicate_succ] at hw
        simp [walk, walk_ones] at hw
      unfold RB
      rw [show startW false (true :: (rf t true ++ false :: Z)) n =
          some ([false, false, false, false], true, rf t false ++ true :: Z, n + 1, 2 ^ (n + 1) - 1) by
        simp only [startW, lead_rf true false Z (by decide) t]]
      dsimp only
      simp only [W]
      rw [stepW_tick _ _ _ _ _ (by omega)]
      dsimp only
      exact W_complete n i b δ _ _ _ _ _ _ _ (true :: (rf t true ++ false :: Z)) .O false false 0 0
        ⟨2, by omega, Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, rfl, rfl, rfl, ⟨_, rfl, (inc_rf_true Z t).symm⟩, by omega, by omega⟩)))⟩
        hw (by simp) (fun _ => rfl) rfl (by omega) (by omega) (by simp)

/-- **Whenever the closed map's walk stops, the machine follows it.**  For `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`:
if the map's walk over the digit pairs of N stops after i pairs with next header b, and 2 i + 2 ≤ |N| ≤ n + 1, the
machine goes from the V = 0 moment (h, N, n) to the V = 0 moment (b, u, n + c), c = 5 i + 3, with
u = (N >> (2 i + 1)) + 2^(n + c) − δ written with n + c + 1 digits, so the bound |u| ≤ (n + c) + 1 holds again. -/
theorem rebuild_complete (h : Bool) (N : List Bool) (n : Nat) (hn : 1 ≤ n) (i : Nat) (b : Bool) (δ : Nat)
    (hw : walk h (pairsOf N) = some (i, b, δ)) (hL : N.length ≤ n + 1) (hi : 2 * i + 2 ≤ N.length) :
    ∃ u, Reach (mcfg h N n) (mcfg b u (n + 5 * i + 3)) ∧ u.length = n + 5 * i + 3 + 1 ∧
      val u + δ = val (N.drop (2 * i + 1)) + 2 ^ (n + 5 * i + 3) := by
  have H := RB_complete h N n hn i b δ hw hL hi
  obtain ⟨⟨h', X', lv', vv'⟩, hR⟩ := Option.ne_none_iff_exists'.mp H
  obtain ⟨i1, δ1, pre, hw1, hN, hpre, hlv, hvv⟩ := RB_closed _ h N n hn h' X' lv' vv' hR
  rw [hw] at hw1
  simp only [Option.some.injEq, Prod.mk.injEq] at hw1
  obtain ⟨rfl, rfl, rfl⟩ := hw1
  subst hlv
  have hXl : X'.length + (2 * i + 1) = N.length := by rw [hN, List.length_append, hpre]; omega
  have hv := val_lt X'
  have hX1 : 2 ^ X'.length ≤ 2 ^ (n + 5 * i + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP : 2 ^ (X'.length + (n + 5 * i + 3 + 1 - X'.length)) = 2 * 2 ^ (n + 5 * i + 3) := by
    rw [show X'.length + (n + 5 * i + 3 + 1 - X'.length) = (n + 5 * i + 3) + 1 by omega, pow_succ2]
  obtain ⟨i', δ', u, hw', hReach, hul, hX, hu⟩ :=
    rebuild_closed _ h N n hn b X' _ vv' hR (n + 5 * i + 3 + 1 - X'.length) (by rw [hP]; omega)
  rw [hw] at hw'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, -, rfl⟩ := hw'
  exact ⟨u, hReach, by omega, by rw [← hX]; exact hu⟩

end H49767
