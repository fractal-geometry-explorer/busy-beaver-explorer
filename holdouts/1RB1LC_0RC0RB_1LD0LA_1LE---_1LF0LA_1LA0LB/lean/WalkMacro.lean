import WalkSteps

/-!
# The whole rebuild, from one V = 0 moment to the next

`mcfg h X n` is the clean configuration at a V = 0 moment: `0^inf X 00 D> H (11)^n 1 0^inf`, the up-counter's
digits X in 5-cell words (least significant next to the gap, its top digit the sentinel 1), header `hdr h`
(`0110101` for false, `0110111` for true) and a down-counter of n digits 0.

A rebuild is the first step (`Steps_start.lean`, written here as `startW`), the walk (`W`, `WalkSteps.lean`) and a
phase of ticks that adds the new V to the up-counter (`phase_to_zero`).  `RB` composes the first two as a partial
function; `rebuild_RB` proves that the machine goes from `mcfg h X n` to the next V = 0 moment whenever `RB`
returns a result: new header h', new up-counter X' + V' (in a width of the caller's choice, wide enough for the
sum), and a down-counter of lv' digits 0.  No hypothesis beyond `RB` returning: the bounds that the step theorems
need on V are checked by `RB` itself.
-/

set_option linter.unusedVariables false

namespace H49767
open TM

local notation "rf" => List.replicate

/-- The V = 0 moment (h, X, n). -/
def mcfg (h : Bool) (X : List Bool) (n : Nat) : Config :=
  ⟨cons false (cons false (encU X blank)), app (hdr h) (encV (rf n false) (cons true blank)), .D⟩

/-- The first step of a rebuild (`Steps_start.lean`), for n ≥ 1. -/
def startW (h : Bool) (X : List Bool) (n : Nat) : Option Out :=
  match h with
  | true =>
    match (lead true X).2 with
    | false :: X0 => some ([false], false, rf (lead true X).1 false ++ true :: X0, n, 2 ^ n - 1)
    | _ => none
  | false =>
    match X with
    | false :: X0 => some ([false, false, false, true], true, X0, n + 1, 2 * (2 ^ n - 1))
    | true :: X1 =>
      match (lead true X1).2 with
      | false :: X0 => some ([false, false, false, false], true, rf (lead true X1).1 false ++ true :: X0, n + 1,
          2 ^ (n + 1) - 1)
      | _ => none
    | [] => none

theorem cons_true_cons_false_blank : cons true (cons false blank) = cons true blank := by
  rw [cons_false_blank]

theorem val_rf_true (w : Nat) : val (rf w true) = 2 ^ w - 1 := by
  have := val_replicate_true w; omega

theorem startW_ok (h : Bool) (X : List Bool) (n : Nat) (hn : 1 ≤ n) (o : Out) (H : startW h X n = some o) :
    ∃ v : List Bool, v.length = o.2.2.2.1 ∧ val v = o.2.2.2.2 ∧
      Reach (mcfg h X n) (ccfg o.1 o.2.1 o.2.2.1 blank v (cons true blank)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases h with
  | true =>
    simp only [startW] at H
    split at H
    · rename_i X0 hX
      simp only [Option.some.injEq] at H; subst H
      have e := lead_spec true X
      rw [hX] at e
      refine ⟨rf (m + 1) true, by simp, val_rf_true _, ?_⟩
      have st := step_start_h7 m (lead true X).1 X0 blank blank
      rw [← e, cons_true_cons_false_blank] at st
      simpa only [mcfg, ccfg, hdr] using st
    · cases H
  | false =>
    simp only [startW] at H
    split at H
    · rename_i X0
      simp only [Option.some.injEq] at H; subst H
      refine ⟨false :: rf (m + 1) true, by simp, ?_, ?_⟩
      · simp only [val, val_rf_true]; simp
      · have st := step_start_h5_0 m X0 blank blank
        rw [cons_true_cons_false_blank] at st
        simpa only [mcfg, ccfg, hdr] using st
    · rename_i X1
      split at H
      · rename_i X0 hX
        simp only [Option.some.injEq] at H; subst H
        have e := lead_spec true X1
        rw [hX] at e
        refine ⟨rf (m + 2) true, by simp, val_rf_true _, ?_⟩
        have st := step_start_h5_1 m (lead true X1).1 X0 blank blank
        rw [← e, cons_true_cons_false_blank] at st
        simpa only [mcfg, ccfg, hdr] using st
      · cases H
    · cases H

/-- The rebuild up to the end of the walk: (new header, unread digits, length and value of the new V). -/
def RB (fuel : Nat) (h : Bool) (X : List Bool) (n : Nat) : Option (Bool × List Bool × Nat × Nat) :=
  match startW h X n with
  | some o => W fuel o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2
  | none => none

theorem encU_zeros_blank (m : Nat) : encU (rf m false) blank = blank := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, encU, ih, dU, app]
    simp only [cons_false_blank]

/-- **The rebuild.**  If `RB` returns (h', X', lv', vv'), the machine goes from the V = 0 moment (h, X, n) to the
V = 0 moment with header h', up-counter X' + vv' (written in X'.length + m digits, for any m with room for the
sum) and a down-counter of lv' digits. -/
theorem rebuild_RB (fuel : Nat) (h : Bool) (X : List Bool) (n : Nat) (hn : 1 ≤ n) (h' : Bool) (X' : List Bool)
    (lv' vv' : Nat) (H : RB fuel h X n = some (h', X', lv', vv')) (m : Nat)
    (hm : val X' + vv' < 2 ^ (X'.length + m)) :
    ∃ u : List Bool, Reach (mcfg h X n) (mcfg h' u lv') ∧ u.length = X'.length + m ∧ val u = val X' + vv' := by
  unfold RB at H
  split at H
  · rename_i o ho
    obtain ⟨v, hl, hv, hR1⟩ := startW_ok h X n hn o ho
    obtain ⟨z, hzl, hzv, hR2⟩ := W_ok fuel _ _ _ _ _ h' X' lv' vv' H v hl hv blank (cons true blank)
    have e : ccfg [] h' X' blank z (cons true blank) = tcfg (hdr h') (X' ++ rf m false) z blank (cons true blank) := by
      simp only [ccfg, tcfg, app, encU_append, encU_zeros_blank]
    have hu : val (X' ++ rf m false) + val z < 2 ^ (X' ++ rf m false).length := by
      simp only [val_append, val_replicate_false, List.length_append, List.length_replicate]; omega
    obtain ⟨u, s, hs, hul, huv⟩ := phase_to_zero (hdr h') (hdr_or h') _ z blank (cons true blank) hu
    refine ⟨u, hR1.trans (hR2.trans ?_), ?_, ?_⟩
    · rw [e, hzl] at *
      exact ⟨s, by rw [hzl] at hs; simpa only [mcfg, tcfg] using hs⟩
    · simp [hul]
    · rw [huv, hzv]; simp [val_append, val_replicate_false]
  · cases H

end H49767
