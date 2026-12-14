import WalkCorr_1h5
import WalkCorr_001h7
import WalkCorr_1001h5
import WalkCorr_1001h7
import WalkCorr_11h7
import WalkCorr_0001h5
import WalkCorr_0001h7

/-!
# The rebuild is the closed map

`RB_closed`: when the step-level rebuild `RB` of `WalkMacro.lean` ends, the closed map's walk over the pairs of the
counter's digits (`DeltaBound.walk`) stops after i pairs with the same next header, the rebuild has read exactly
j = 2 i + 1 digits, the new down-counter has n + 5 i + 3 digits and its value is 2^(n + 5 i + 3) − δ.  With
`rebuild_RB` this gives `rebuild_closed`: the machine goes from the V = 0 moment (h, N, n) to the V = 0 moment
(b, n + c, (N >> j) + 2^(n + c) − δ) with c = 5 i + 3, the closed rebuild map of `py/map.py`.

The proof is an induction over the steps of `W`: every step keeps the walk in a state that corresponds to a state of
the map (`Corr`), one generated lemma per step family (`WalkCorr_*.lean`, written by `py/gen_corr.py`).
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

theorem corr_tick : CorrStep f_tick := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [f_tick] at H

theorem fams_corr : ∀ f ∈ fams, CorrStep f := by
  intro f hf
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact corr_tick
  · exact corr_0001h5_z0_v0
  · exact corr_0001h5_z0_v1
  · exact corr_0001h5_z1
  · exact corr_0001h5_a0_v0
  · exact corr_0001h5_a0_v1
  · exact corr_0001h5_a1_v0
  · exact corr_0001h5_a1_v1
  · exact corr_0001h5_01_v0
  · exact corr_0001h5_01_v1
  · exact corr_0001h5_11
  · exact corr_0001h5_0010_v0
  · exact corr_0001h5_0010_v1
  · exact corr_0001h5_1010_v0
  · exact corr_0001h5_1010_v1
  · exact corr_0001h5_c
  · exact corr_0001h5_c1
  · exact corr_0001h7_z0_v0
  · exact corr_0001h7_z0_v1
  · exact corr_0001h7_z1
  · exact corr_0001h7_a0_v0
  · exact corr_0001h7_a0_v1
  · exact corr_0001h7_a1_v0
  · exact corr_0001h7_a1_v1
  · exact corr_0001h7_01_v0
  · exact corr_0001h7_01_v1
  · exact corr_0001h7_11
  · exact corr_0001h7_0010_v0
  · exact corr_0001h7_0010_v1
  · exact corr_0001h7_1010_v0
  · exact corr_0001h7_1010_v1
  · exact corr_0001h7_c
  · exact corr_0001h7_c1
  · exact corr_001h7_e
  · exact corr_001h7_o0
  · exact corr_001h7_o1
  · exact corr_001h7_e0
  · exact corr_001h7_e1
  · exact corr_001h7_01
  · exact corr_001h7_010
  · exact corr_001h7_110
  · exact corr_001h7_011
  · exact corr_001h7_111
  · exact corr_1001h5_oo
  · exact corr_1001h5_e0
  · exact corr_1001h5_e1
  · exact corr_1001h5_o0
  · exact corr_1001h5_o1
  · exact corr_1001h5_00
  · exact corr_1001h5_10
  · exact corr_1001h5_001
  · exact corr_1001h5_0011
  · exact corr_1001h5_1011
  · exact corr_1001h5_0101
  · exact corr_1001h5_1101
  · exact corr_1001h5_00111
  · exact corr_1001h5_010111
  · exact corr_1001h5_110111
  · exact corr_1001h7_oo
  · exact corr_1001h7_e0
  · exact corr_1001h7_e1
  · exact corr_1001h7_o0
  · exact corr_1001h7_o1
  · exact corr_1001h7_00
  · exact corr_1001h7_10
  · exact corr_1001h7_001
  · exact corr_1001h7_0011
  · exact corr_1001h7_1011
  · exact corr_1001h7_0101
  · exact corr_1001h7_1101
  · exact corr_1001h7_00111
  · exact corr_1001h7_010111
  · exact corr_1001h7_110111
  · exact corr_11h7_oo
  · exact corr_11h7_e0
  · exact corr_11h7_e1
  · exact corr_11h7_o0
  · exact corr_11h7_o1
  · exact corr_11h7_00
  · exact corr_11h7_10
  · exact corr_11h7_001
  · exact corr_11h7_0011
  · exact corr_11h7_1011
  · exact corr_11h7_0101
  · exact corr_11h7_1101
  · exact corr_11h7_00111
  · exact corr_11h7_010111
  · exact corr_11h7_110111
  · exact corr_1h5_e
  · exact corr_1h5_o0
  · exact corr_1h5_o1
  · exact corr_1h5_e0
  · exact corr_1h5_e1
  · exact corr_1h5_01
  · exact corr_1h5_010
  · exact corr_1h5_110
  · exact corr_1h5_011
  · exact corr_1h5_111

theorem stepW_corr (n : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (R : List Bool) (mode : Mode)
    (flag borrow : Bool) (p d : Nat) (o : Out) (hC : Corr n S h X lv vv R mode flag borrow p d)
    (H : stepW S h X lv vv = some o) : MapNext n o R mode flag borrow p d := by
  obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some H
  exact fams_corr f hf n S h X lv vv R mode flag borrow p d o hC he

theorem stepW_tick (S0 : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (h1 : 1 ≤ vv) :
    stepW (false :: S0) h X lv vv = some (true :: S0, h, X, lv, vv - 1) := by
  unfold stepW
  rw [fams, List.findSome?_cons]
  simp only [f_tick, if_pos h1]

theorem corr_head {n S h X lv vv R mode flag borrow p d} (hC : Corr n S h X lv vv R mode flag borrow p d) :
    ∃ S1, S = true :: S1 := by
  obtain ⟨D, -, hc⟩ := hC
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨_, rfl⟩

/-- The walk from a corresponding state ends where the map stops. -/
theorem W_corr (n : Nat) (N : List Bool) (w : Option (Nat × Bool × Nat)) :
    ∀ (fuel : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (R : List Bool) (mode : Mode)
      (flag borrow : Bool) (p d : Nat) (pre : List Bool) (h' : Bool) (X' : List Bool) (lv' vv' : Nat),
      Corr n S h X lv vv R mode flag borrow p d → N = pre ++ R → pre.length = 2 * p →
      w = walkAux (pairsOf R) mode flag borrow 0 p d → W fuel S h X lv vv = some (h', X', lv', vv') →
      ∃ i δ pre', w = some (i, h', δ) ∧ N = pre' ++ X' ∧ pre'.length = 2 * i + 1 ∧ lv' = n + 5 * i + 3 ∧
        vv' + δ = 2 ^ lv'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, HW => by simp [W] at HW
  | 1, S, h, X, lv, vv, R, mode, flag, borrow, p, d, pre, h', X', lv', vv', hC, _, _, _, HW => by
    obtain ⟨S1, rfl⟩ := corr_head hC
    simp only [W] at HW
    split at HW
    · simp [W] at HW
    · cases HW
  | fuel + 2, S, h, X, lv, vv, R, mode, flag, borrow, p, d, pre, h', X', lv', vv', hC, hN, hpre, hw, HW => by
    obtain ⟨S1, rfl⟩ := corr_head hC
    simp only [W] at HW
    split at HW
    · rename_i o ho
      rcases stepW_corr n _ h X lv vv R mode flag borrow p d o hC ho with
        ⟨R', mode', flag', borrow', p', d', pre2, ⟨S0, hS0, hv1, hC'⟩, hwalk, hR, hlen, hlt, -⟩ |
        ⟨i, δ, pre2, hwalk, hS, hlv, hvv, hR, hlen, hlt⟩
      · rw [hS0] at HW
        simp only [W] at HW
        rw [stepW_tick S0 _ _ _ _ hv1] at HW
        exact W_corr n N w fuel (true :: S0) _ _ _ _ R' mode' flag' borrow' p' d' (pre ++ pre2) h' X' lv' vv' hC'
          (by rw [hN, hR, List.append_assoc]) (by rw [List.length_append, hpre, hlen]; omega)
          (by rw [hw, hwalk]) HW
      · rw [hS] at HW
        simp only [W, Option.some.injEq, Prod.mk.injEq] at HW
        obtain ⟨rfl, rfl, rfl, rfl⟩ := HW
        exact ⟨i, δ, pre ++ pre2, by rw [hw, hwalk], by rw [hN, hR, List.append_assoc],
          by rw [List.length_append, hpre, hlen]; omega, hlv, by rw [hlv]; exact hvv⟩
    · cases HW

theorem pow_succ2 (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **The step-level rebuild is the closed map.** -/
theorem RB_closed (fuel : Nat) (h : Bool) (N : List Bool) (n : Nat) (hn : 1 ≤ n) (h' : Bool) (X' : List Bool)
    (lv' vv' : Nat) (H : RB fuel h N n = some (h', X', lv', vv')) :
    ∃ i δ pre, walk h (pairsOf N) = some (i, h', δ) ∧ N = pre ++ X' ∧ pre.length = 2 * i + 1 ∧
      lv' = n + 5 * i + 3 ∧ vv' + δ = 2 ^ lv' := by
  have hp1 : 2 ≤ 2 ^ n := two_le_pow2 n hn
  have hp2 := pow_succ2 n
  unfold RB at H
  split at H
  · rename_i o ho
    rcases fuel with _ | fuel
    · simp [W] at H
    cases h with
    | true =>
      simp only [startW] at ho
      split at ho
      · rename_i X0 hX
        simp only [Option.some.injEq] at ho; subst ho
        have e := lead_spec true N
        rw [hX] at e
        have hinc : rf (lead true N).1 false ++ true :: X0 = inc N := by
          rw [← inc_rf_true]; exact congrArg inc e.symm
        simp only [W] at H
        rw [stepW_tick _ _ _ _ _ (by omega)] at H
        dsimp only at H
        exact W_corr n N _ fuel _ _ _ _ _ N .Q false false 0 0 [] h' X' lv' vv'
          ⟨2, by omega, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hinc, by omega, by omega⟩⟩
          rfl rfl rfl H
      · cases ho
    | false =>
      simp only [startW] at ho
      split at ho
      · rename_i X0
        simp only [Option.some.injEq] at ho; subst ho
        simp only [W] at H
        rw [stepW_tick _ _ _ _ _ (by omega)] at H
        dsimp only at H
        exact W_corr n _ _ fuel _ _ _ _ _ (false :: X0) .O false false 0 0 [] h' X' lv' vv'
          ⟨3, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, by simp⟩))⟩
          rfl rfl rfl H
      · rename_i X1
        split at ho
        · rename_i X0 hX
          simp only [Option.some.injEq] at ho; subst ho
          have e := lead_spec true X1
          rw [hX] at e
          have hinc : rf (lead true X1).1 false ++ true :: X0 = inc X1 := by
            rw [← inc_rf_true]; exact congrArg inc e.symm
          simp only [W] at H
          rw [stepW_tick _ _ _ _ _ (by omega)] at H
          dsimp only at H
          exact W_corr n _ _ fuel _ _ _ _ _ (true :: X1) .O false false 0 0 [] h' X' lv' vv'
            ⟨2, by omega, Or.inr (Or.inr (Or.inr (Or.inr
              ⟨rfl, rfl, rfl, rfl, ⟨X1, rfl, hinc⟩, by omega, by omega⟩)))⟩
            rfl rfl rfl H
        · cases ho
      · cases ho
  · cases H

/-- **The rebuild of `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` is the closed map.**  If the step-level rebuild
ends, the machine goes from the V = 0 moment (h, N, n) to the V = 0 moment (h', u, n + c) with c = 5 i + 3 and
u = (N >> j) + 2^(n + c) − δ, j = 2 i + 1, where (i, h', δ) is the map's walk over the digit pairs of N. -/
theorem rebuild_closed (fuel : Nat) (h : Bool) (N : List Bool) (n : Nat) (hn : 1 ≤ n) (h' : Bool) (X' : List Bool)
    (lv' vv' : Nat) (H : RB fuel h N n = some (h', X', lv', vv')) (m : Nat)
    (hm : val X' + vv' < 2 ^ (X'.length + m)) :
    ∃ i δ u, walk h (pairsOf N) = some (i, h', δ) ∧ Reach (mcfg h N n) (mcfg h' u (n + 5 * i + 3)) ∧
      u.length = X'.length + m ∧ X' = N.drop (2 * i + 1) ∧ val u + δ = val X' + 2 ^ (n + 5 * i + 3) := by
  obtain ⟨i, δ, pre, hw, hN, hpre, hlv, hvv⟩ := RB_closed fuel h N n hn h' X' lv' vv' H
  obtain ⟨u, hR, hul, huv⟩ := rebuild_RB fuel h N n hn h' X' lv' vv' H m hm
  refine ⟨i, δ, u, hw, hlv ▸ hR, hul, ?_, ?_⟩
  · rw [hN, ← hpre, List.drop_left]
  · rw [← hlv]; omega

end H49767
