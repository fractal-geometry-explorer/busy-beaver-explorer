import Steps_1001h5
import Steps_1001h7
import Steps_11h7
import Steps_1h5
import Steps_001h7
import Steps_0001h5
import Steps_0001h7
import Steps_start

/-!
# The whole walk of the rebuild, as one function

Written by `py/gen_walk.py` from the statements of the step theorems in `Steps_*.lean`; do not edit.
Each step theorem becomes a partial function `f_<name>` on (suffix S, header h, unread digits X, length and value
of the down-counter): it applies when the suffix and header are its own and X starts with its digit pattern, and
returns the next (suffix, header, digits, length, value).  `f_<name>_ok` proves that the machine goes from the
clean configuration `ccfg S h X Ltop v R0` to the one it returns, for every down-counter v of that length and value.
A suffix starting with 0 is a tick (`tick_step`).  `W` iterates these until the suffix is empty; `W_ok` is the
induction that composes them.
-/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H49767
open TM

local notation "rf" => List.replicate

def hdr : Bool → List Bool
  | false => hdr0
  | true => hdr1

/-- The clean configuration: suffix S above the gap `00`, the unread digits X of the up-counter above it. -/
def ccfg (S : List Bool) (h : Bool) (X : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) : Config :=
  ⟨cons false (cons false (app S (encU X Ltop))), app (hdr h) (encV v R0), .D⟩

/-- The leading run of b: its length and the rest. -/
def lead (b : Bool) : List Bool → Nat × List Bool
  | [] => (0, [])
  | x :: xs => if x = b then ((lead b xs).1 + 1, (lead b xs).2) else (0, x :: xs)

theorem lead_spec (b : Bool) : ∀ X : List Bool, X = rf (lead b X).1 b ++ (lead b X).2
  | [] => rfl
  | x :: xs => by
    unfold lead
    by_cases hx : x = b
    · simp only [hx, ite_true, List.replicate_succ, List.cons_append]; exact congrArg _ (lead_spec b xs)
    · simp [hx]

def stripL : List Bool → List Bool → Option (List Bool)
  | [], X => some X
  | a :: L, b :: X => if a = b then stripL L X else none
  | _ :: _, [] => none

theorem stripL_ok : ∀ (L X Y : List Bool), stripL L X = some Y → X = L ++ Y
  | [], X, Y, h => by simp [stripL] at h; simp [h]
  | a :: L, b :: X, Y, h => by
    unfold stripL at h
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h; rw [stripL_ok L X Y h]; rfl
    · simp [hab] at h
  | _ :: _, [], Y, h => by simp [stripL] at h

/-- X = rf (2 r + a) b ++ (L ++ Y): returns (r, Y). -/
def matchRun (b : Bool) (a : Nat) (L X : List Bool) : Option (Nat × List Bool) :=
  if a ≤ (lead b X).1 ∧ ((lead b X).1 - a) % 2 = 0 then
    match stripL L (lead b X).2 with
    | some Y => some (((lead b X).1 - a) / 2, Y)
    | none => none
  else none

theorem matchRun_ok (b : Bool) (a : Nat) (L X : List Bool) (r : Nat) (Y : List Bool)
    (h : matchRun b a L X = some (r, Y)) : X = rf (2 * r + a) b ++ (L ++ Y) := by
  unfold matchRun at h
  split at h
  · rename_i hc
    split at h
    · rename_i Y' hY
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e := stripL_ok L _ _ hY
      have e2 : 2 * (((lead b X).1 - a) / 2) + a = (lead b X).1 := by omega
      rw [e2, ← e]; exact lead_spec b X
    · cases h
  · cases h

/-- Y = rf (s + 1) true ++ ([false] ++ Z): returns (s, Z). -/
def matchC (Y : List Bool) : Option (Nat × List Bool) :=
  match (lead true Y).1, (lead true Y).2 with
  | t + 1, false :: Z => some (t, Z)
  | _, _ => none

theorem matchC_ok (Y : List Bool) (s : Nat) (Z : List Bool) (h : matchC Y = some (s, Z)) :
    Y = rf (s + 1) true ++ ([false] ++ Z) := by
  unfold matchC at h
  have e := lead_spec true Y
  split at h
  · rename_i t Z' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h1, h2] at e; exact e
  · cases h

theorem split_low1 (v : List Bool) (h : 1 ≤ v.length) (b : Bool) (hb : val v % 2 = (if b then 1 else 0)) :
    ∃ v', v = [b] ++ v' ∧ v'.length + 1 = v.length ∧ val v' = val v / 2 := by
  cases v with
  | nil => simp at h
  | cons x v' =>
    have hx : x = b := by
      cases x <;> cases b <;> simp [val] at hb ⊢ <;> omega
    subst hx
    refine ⟨v', rfl, rfl, ?_⟩
    cases x <;> simp [val] <;> omega

/-- the result of one step: (suffix, header, unread digits, length of V, value of V) -/
abbrev Out := List Bool × Bool × List Bool × Nat × Nat

def Sound (f : List Bool → Bool → List Bool → Nat → Nat → Option Out) : Prop :=
  ∀ S h X lv vv o, f S h X lv vv = some o → ∀ (v : List Bool), v.length = lv → val v = vv → ∀ (Ltop R0 : Tape),
    ∃ z : List Bool, z.length = o.2.2.2.1 ∧ val z = o.2.2.2.2 ∧
      Reach (ccfg S h X Ltop v R0) (ccfg o.1 o.2.1 o.2.2.1 Ltop z R0)

/-- A tick: a suffix starting with 0 gets a 1 there, V goes down by one. -/
def f_tick (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  match S with
  | false :: S0 => if 1 ≤ vv then some (true :: S0, h, X, lv, vv - 1) else none
  | _ => none

theorem hdr_or (h : Bool) : hdr h = hdr0 ∨ hdr h = hdr1 := by cases h <;> simp [hdr]

theorem f_tick_ok : Sound f_tick := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_tick at H
  split at H
  · rename_i S0
    split at H
    · rename_i h1
      simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
      obtain ⟨z, hzl, hzv, hR⟩ := tick_step (hdr h) (hdr_or h) S0 (encU X Ltop) v R0 h1
      exact ⟨z, hzl, by simp; omega, hR⟩
    · cases H
  · cases H

def f_0001h5_z0_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 2 [true, false] X with
    | some (r, Y) =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 4) ≤ (vv / 2) then some ([], false, Y, (rf (5 * r + 10) true ++ [false, true]).length + ((lv - 1) + 1), val (rf (5 * r + 10) true ++ [false, true]) + 2 ^ (rf (5 * r + 10) true ++ [false, true]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_z0_v0_ok : Sound f_0001h5_z0_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_z0_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_z0_v0 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 10) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_z0_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 2 [true, false] X with
    | some (r, Y) =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 4) ≤ (vv / 2) then some ([], false, Y, (rf (5 * r + 10) true ++ [false, true]).length + ((lv - 1) + 1), val (rf (5 * r + 10) true ++ [false, true]) + 2 ^ (rf (5 * r + 10) true ++ [false, true]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (24 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_z0_v1_ok : Sound f_0001h5_z0_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_z0_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_z0_v1 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 10) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_z1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 2 [true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 5) ≤ vv then some ([], true, Y, (rf (5 * r + 10) false ++ [true, true]).length + (lv + 0), val (rf (5 * r + 10) false ++ [true, true]) + 2 ^ (rf (5 * r + 10) false ++ [true, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_z1_ok : Sound f_0001h5_z1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_z1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_z1 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 10) false ++ [true, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_a0_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 3 [true, false, false] X with
    | some (r, Y) =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, false], true, Y, (rf (5 * r + 13) true ++ [false, true]).length + ((lv - 1) + 1), val (rf (5 * r + 13) true ++ [false, true]) + 2 ^ (rf (5 * r + 13) true ++ [false, true]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_a0_v0_ok : Sound f_0001h5_a0_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_a0_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_a0_v0 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 13) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_a0_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 3 [true, false, false] X with
    | some (r, Y) =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, false], true, Y, (rf (5 * r + 13) true ++ [false, true]).length + ((lv - 1) + 1), val (rf (5 * r + 13) true ++ [false, true]) + 2 ^ (rf (5 * r + 13) true ++ [false, true]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_a0_v1_ok : Sound f_0001h5_a0_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_a0_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_a0_v1 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 13) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_a1_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 3 [true, false, true] X with
    | some (r, Y) =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false] ++ rf (5 * r + 12) true ++ [false, true]).length + ((lv - 1) + 1), val ([false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, true]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_a1_v0_ok : Sound f_0001h5_a1_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_a1_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_a1_v0 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false] ++ rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_a1_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 3 [true, false, true] X with
    | some (r, Y) =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false] ++ rf (5 * r + 12) true ++ [false, true]).length + ((lv - 1) + 1), val ([false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, true]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h5_a1_v1_ok : Sound f_0001h5_a1_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_a1_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_a1_v1 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false] ++ rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_01_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [true, false] X with
    | some Y =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ≤ (vv / 2) then some ([], false, Y, ([true, true, true, true, true, false, true]).length + ((lv - 1) + 1), val ([true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, false, true]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_0001h5_01_v0_ok : Sound f_0001h5_01_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_01_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_01_v0  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_01_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [true, false] X with
    | some Y =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ≤ (vv / 2) then some ([], false, Y, ([true, true, true, true, true, false, true]).length + ((lv - 1) + 1), val ([true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, false, true]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 3)))
      else none
    | none => none
  else none

theorem f_0001h5_01_v1_ok : Sound f_0001h5_01_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_01_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_01_v1  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_11 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [true, true] X with
    | some Y =>
      if 4 ≤ vv then some ([], true, Y, ([false, false, false, false, false, true, true]).length + (lv + 0), val ([false, false, false, false, false, true, true]) + 2 ^ ([false, false, false, false, false, true, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_0001h5_11_ok : Sound f_0001h5_11 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_11 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_11  Y Ltop v R0 hc
        refine ⟨([false, false, false, false, false, true, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_0010_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [false, true, false, false] X with
    | some Y =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, false], true, Y, ([true, true, true, true, true, true, true, true, false, true]).length + ((lv - 1) + 1), val ([true, true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, true, false, true]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10)))
      else none
    | none => none
  else none

theorem f_0001h5_0010_v0_ok : Sound f_0001h5_0010_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_0010_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_0010_v0  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_0010_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [false, true, false, false] X with
    | some Y =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, false], true, Y, ([true, true, true, true, true, true, true, true, false, true]).length + ((lv - 1) + 1), val ([true, true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, true, false, true]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9)))
      else none
    | none => none
  else none

theorem f_0001h5_0010_v1_ok : Sound f_0001h5_0010_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_0010_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_0010_v1  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_1010_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [false, true, false, true] X with
    | some Y =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false, true, true, true, true, true, true, true, false, true]).length + ((lv - 1) + 1), val ([false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, true, true, true, true, true, true, true, false, true]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10)))
      else none
    | none => none
  else none

theorem f_0001h5_1010_v0_ok : Sound f_0001h5_1010_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_1010_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_1010_v0  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_1010_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [false, true, false, true] X with
    | some Y =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false, true, true, true, true, true, true, true, false, true]).length + ((lv - 1) + 1), val ([false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, true, true, true, true, true, true, true, false, true]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9)))
      else none
    | none => none
  else none

theorem f_0001h5_1010_v1_ok : Sound f_0001h5_1010_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_1010_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_1010_v1  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h5_c (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match matchRun false 3 [true] X with
    | some (r, Y) =>
      match matchC Y with
      | some (s, Z) =>
        if 2 ^ (2 * r + 6) ≤ vv then some ([false], false, (rf s false ++ [true] ++ Z), (rf (5 * r + 12) true ++ [false, true]).length + (lv + 0), val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0)))
        else none
      | none => none
    | none => none
  else none

theorem f_0001h5_c_ok : Sound f_0001h5_c := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_c at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i s Z hc
        have hY := matchC_ok _ _ _ hc
        subst hY
        split at H
        · rename_i hc
          simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
          obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_c r s Z Ltop v R0 hc
          refine ⟨(rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · rw [val_append]; congr 2
            all_goals generalize 2 ^ (2 * r) = Q at *
            all_goals omega
          · simpa only [ccfg, hdr, List.append_assoc] using hR
        · cases H
      · cases H
    · cases H
  · cases H

def f_0001h5_c1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = false then
    match stripL [false, true] X with
    | some Y =>
      match matchC Y with
      | some (s, Z) =>
        if 16 ≤ vv then some ([false], false, (rf s false ++ [true] ++ Z), ([true, true, true, true, true, true, true, false, true]).length + (lv + 0), val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 10)))
        else none
      | none => none
    | none => none
  else none

theorem f_0001h5_c1_ok : Sound f_0001h5_c1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h5_c1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i s Z hc
        have hY := matchC_ok _ _ _ hc
        subst hY
        split at H
        · rename_i hc
          simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
          obtain ⟨z, hzl, hzv, hR⟩ := step_0001h5_c1 s Z Ltop v R0 hc
          refine ⟨([true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · rw [val_append]; congr 2
            all_goals omega
          · simpa only [ccfg, hdr, List.append_assoc] using hR
        · cases H
      · cases H
    · cases H
  · cases H

def f_0001h7_z0_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 2 [true, false] X with
    | some (r, Y) =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 4) ≤ (vv / 2) then some ([], false, Y, (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1), val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_z0_v0_ok : Sound f_0001h7_z0_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_z0_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_z0_v0 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 10) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_z0_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 2 [true, false] X with
    | some (r, Y) =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 4) ≤ (vv / 2) then some ([], false, Y, (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1), val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (24 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_z0_v1_ok : Sound f_0001h7_z0_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_z0_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_z0_v1 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 10) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_z1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 2 [true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 5) ≤ vv then some ([], true, Y, (rf (5 * r + 10) false ++ [true, false]).length + (lv + 0), val (rf (5 * r + 10) false ++ [true, false]) + 2 ^ (rf (5 * r + 10) false ++ [true, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_z1_ok : Sound f_0001h7_z1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_z1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_z1 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 10) false ++ [true, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_a0_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 3 [true, false, false] X with
    | some (r, Y) =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, false], true, Y, (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1), val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_a0_v0_ok : Sound f_0001h7_a0_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_a0_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_a0_v0 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 13) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_a0_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 3 [true, false, false] X with
    | some (r, Y) =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, false], true, Y, (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1), val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_a0_v1_ok : Sound f_0001h7_a0_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_a0_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_a0_v1 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨(rf (5 * r + 13) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_a1_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 3 [true, false, true] X with
    | some (r, Y) =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1), val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_a1_v0_ok : Sound f_0001h7_a1_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_a1_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_a1_v0 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false] ++ rf (5 * r + 12) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_a1_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 3 [true, false, true] X with
    | some (r, Y) =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ^ (2 * r + 5) ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1), val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * (2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_0001h7_a1_v1_ok : Sound f_0001h7_a1_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_a1_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_a1_v1 r Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false] ++ rf (5 * r + 12) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_01_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [true, false] X with
    | some Y =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 2 ≤ (vv / 2) then some ([], false, Y, ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1), val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_0001h7_01_v0_ok : Sound f_0001h7_01_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_01_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_01_v0  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_01_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [true, false] X with
    | some Y =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 2 ≤ (vv / 2) then some ([], false, Y, ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1), val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 3)))
      else none
    | none => none
  else none

theorem f_0001h7_01_v1_ok : Sound f_0001h7_01_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_01_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_01_v1  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_11 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [true, true] X with
    | some Y =>
      if 4 ≤ vv then some ([], true, Y, ([false, false, false, false, false, true, false]).length + (lv + 0), val ([false, false, false, false, false, true, false]) + 2 ^ ([false, false, false, false, false, true, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_0001h7_11_ok : Sound f_0001h7_11 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_11 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_11  Y Ltop v R0 hc
        refine ⟨([false, false, false, false, false, true, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_0010_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [false, true, false, false] X with
    | some Y =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, false], true, Y, ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1), val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10)))
      else none
    | none => none
  else none

theorem f_0001h7_0010_v0_ok : Sound f_0001h7_0010_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_0010_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_0010_v0  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_0010_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [false, true, false, false] X with
    | some Y =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, false], true, Y, ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1), val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9)))
      else none
    | none => none
  else none

theorem f_0001h7_0010_v1_ok : Sound f_0001h7_0010_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_0010_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_0010_v1  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([true, true, true, true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_1010_v0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [false, true, false, true] X with
    | some Y =>
      if vv % 2 = 0 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1), val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10)))
      else none
    | none => none
  else none

theorem f_0001h7_1010_v0_ok : Sound f_0001h7_1010_v0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_1010_v0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 false (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_1010_v0  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false, true, true, true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_1010_v1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [false, true, false, true] X with
    | some Y =>
      if vv % 2 = 1 ∧ 1 ≤ lv ∧ 8 ≤ (vv / 2) then some ([false, false, false, true], true, Y, ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1), val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * (2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9)))
      else none
    | none => none
  else none

theorem f_0001h7_1010_v1_ok : Sound f_0001h7_1010_v1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_1010_v1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 true (by simpa using hc.1)
        obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_1010_v1  Y Ltop v' R0 (by rw [hv']; exact hc.2.2)
        refine ⟨([false, true, true, true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append] at hl' ⊢; omega
        · rw [val_append, ← hv']; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_0001h7_c (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match matchRun false 3 [true] X with
    | some (r, Y) =>
      match matchC Y with
      | some (s, Z) =>
        if 2 ^ (2 * r + 6) ≤ vv then some ([false], false, (rf s false ++ [true] ++ Z), (rf (5 * r + 12) true ++ [false, false]).length + (lv + 0), val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0)))
        else none
      | none => none
    | none => none
  else none

theorem f_0001h7_c_ok : Sound f_0001h7_c := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_c at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i s Z hc
        have hY := matchC_ok _ _ _ hc
        subst hY
        split at H
        · rename_i hc
          simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
          obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_c r s Z Ltop v R0 hc
          refine ⟨(rf (5 * r + 12) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · rw [val_append]; congr 2
            all_goals generalize 2 ^ (2 * r) = Q at *
            all_goals omega
          · simpa only [ccfg, hdr, List.append_assoc] using hR
        · cases H
      · cases H
    · cases H
  · cases H

def f_0001h7_c1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, false] ∧ h = true then
    match stripL [false, true] X with
    | some Y =>
      match matchC Y with
      | some (s, Z) =>
        if 16 ≤ vv then some ([false], false, (rf s false ++ [true] ++ Z), ([true, true, true, true, true, true, true, false, false]).length + (lv + 0), val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 10)))
        else none
      | none => none
    | none => none
  else none

theorem f_0001h7_c1_ok : Sound f_0001h7_c1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_0001h7_c1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i s Z hc
        have hY := matchC_ok _ _ _ hc
        subst hY
        split at H
        · rename_i hc
          simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
          obtain ⟨z, hzl, hzv, hR⟩ := step_0001h7_c1 s Z Ltop v R0 hc
          refine ⟨([true, true, true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · rw [val_append]; congr 2
            all_goals omega
          · simpa only [ccfg, hdr, List.append_assoc] using hR
        · cases H
      · cases H
    · cases H
  · cases H

def f_001h7_e (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match matchRun false 2 [true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 3) ≤ vv then some ([false, false, false], true, Y, (rf (5 * r + 8) true ++ [false, false]).length + (lv + 0), val (rf (5 * r + 8) true ++ [false, false]) + 2 ^ (rf (5 * r + 8) true ++ [false, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_001h7_e_ok : Sound f_001h7_e := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_e at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_e r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 8) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_o0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match matchRun false 3 [true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 4) ≤ vv then some ([false, false, false, false], false, Y, (rf (5 * r + 10) true ++ [false, false]).length + (lv + 0), val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_001h7_o0_ok : Sound f_001h7_o0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_o0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_o0 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 10) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_o1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match matchRun false 3 [true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 4) ≤ vv then some ([false, false, false, true], false, Y, ([false] ++ rf (5 * r + 9) true ++ [false, false]).length + (lv + 0), val ([false] ++ rf (5 * r + 9) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 9) true ++ [false, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_001h7_o1_ok : Sound f_001h7_o1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_o1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_o1 r Y Ltop v R0 hc
        refine ⟨([false] ++ rf (5 * r + 9) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_e0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match matchRun false 2 [true, true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 3) ≤ vv then some ([false, false, false, false], false, Y, ([false, false] ++ rf (5 * r + 8) true ++ [false, false]).length + (lv + 0), val ([false, false] ++ rf (5 * r + 8) true ++ [false, false]) + 2 ^ ([false, false] ++ rf (5 * r + 8) true ++ [false, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_001h7_e0_ok : Sound f_001h7_e0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_e0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_e0 r Y Ltop v R0 hc
        refine ⟨([false, false] ++ rf (5 * r + 8) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_e1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match matchRun false 2 [true, true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 3) ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false] ++ rf (5 * r + 7) true ++ [false, false]).length + (lv + 0), val ([true, true, false] ++ rf (5 * r + 7) true ++ [false, false]) + 2 ^ ([true, true, false] ++ rf (5 * r + 7) true ++ [false, false]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_001h7_e1_ok : Sound f_001h7_e1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_e1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_e1 r Y Ltop v R0 hc
        refine ⟨([true, true, false] ++ rf (5 * r + 7) true ++ [false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_01 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match stripL [true, false] X with
    | some Y =>
      if True then some ([false, false, false], true, Y, ([true, true, true, false, false]).length + (lv + 0), val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_001h7_01_ok : Sound f_001h7_01 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_01 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_01  Y Ltop v R0 
        refine ⟨([true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_010 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match stripL [false, true, false] X with
    | some Y =>
      if 2 ≤ vv then some ([false, false, false, false], false, Y, ([true, true, true, true, true, false, false]).length + (lv + 0), val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 2)))
      else none
    | none => none
  else none

theorem f_001h7_010_ok : Sound f_001h7_010 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_010 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_010  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_110 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match stripL [false, true, true] X with
    | some Y =>
      if 2 ≤ vv then some ([false, false, false, true], false, Y, ([false, true, true, true, true, false, false]).length + (lv + 0), val ([false, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 2)))
      else none
    | none => none
  else none

theorem f_001h7_110_ok : Sound f_001h7_110 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_110 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_110  Y Ltop v R0 hc
        refine ⟨([false, true, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match stripL [true, true, false] X with
    | some Y =>
      if True then some ([false, false, false, false], false, Y, ([false, false, true, true, true, false, false]).length + (lv + 0), val ([false, false, true, true, true, false, false]) + 2 ^ ([false, false, true, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_001h7_011_ok : Sound f_001h7_011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_011  Y Ltop v R0 
        refine ⟨([false, false, true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_001h7_111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false] ∧ h = true then
    match stripL [true, true, true] X with
    | some Y =>
      if True then some ([false, false, false, true], false, Y, ([true, true, false, true, true, false, false]).length + (lv + 0), val ([true, true, false, true, true, false, false]) + 2 ^ ([true, true, false, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_001h7_111_ok : Sound f_001h7_111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_001h7_111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_001h7_111  Y Ltop v R0 
        refine ⟨([true, true, false, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_oo (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match matchRun true 5 [false, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false], true, Y, (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4), val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 12 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_oo_ok : Sound f_1001h5_oo := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_oo at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_oo r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_e0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match matchRun true 4 [false, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 0) ≤ vv then some ([false, false, false, false], false, Y, (rf (5 * r + 9) true ++ [false, true]).length + (lv + 4), val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 12 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_e0_ok : Sound f_1001h5_e0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_e0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_e0 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 9) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_e1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match matchRun true 4 [false, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 0) ≤ vv then some ([false, false, false, true], false, Y, ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4), val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 12 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_e1_ok : Sound f_1001h5_e1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_e1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_e1 r Y Ltop v R0 hc
        refine ⟨([false] ++ rf (5 * r + 8) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_o0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match matchRun true 5 [false, true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false, false], false, Y, ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4), val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 12 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_o0_ok : Sound f_1001h5_o0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_o0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_o0 r Y Ltop v R0 hc
        refine ⟨([false, false] ++ rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_o1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match matchRun true 5 [false, true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4), val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 12 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_o1_ok : Sound f_1001h5_o1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_o1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_o1 r Y Ltop v R0 hc
        refine ⟨([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_00 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [false, false] X with
    | some Y =>
      if True then some ([false, false, false, false], true, Y, ([true, true, true, false, true]).length + (lv + 0), val ([true, true, true, false, true]) + 2 ^ ([true, true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_00_ok : Sound f_1001h5_00 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_00 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_00  Y Ltop v R0 
        refine ⟨([true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_10 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [false, true] X with
    | some Y =>
      if True then some ([false, false, false, true], true, Y, ([false, true, true, false, true]).length + (lv + 0), val ([false, true, true, false, true]) + 2 ^ ([false, true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_10_ok : Sound f_1001h5_10 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_10 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_10  Y Ltop v R0 
        refine ⟨([false, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_001 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, false, false] X with
    | some Y =>
      if True then some ([false, false, false], true, Y, ([true, true, false, true, false, true, false, true]).length + (lv + 0), val ([true, true, false, true, false, true, false, true]) + 2 ^ ([true, true, false, true, false, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_001_ok : Sound f_1001h5_001 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_001 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_001  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_0011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, true, false, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, false], false, Y, ([true, true, true, true, false, true]).length + (lv + 4), val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 8 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_0011_ok : Sound f_1001h5_0011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_0011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_0011  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_1011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, true, false, true] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, true], false, Y, ([false, true, true, true, false, true]).length + (lv + 4), val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 8 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_1011_ok : Sound f_1001h5_1011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_1011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_1011  Y Ltop v R0 hc
        refine ⟨([false, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_0101 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, false, true, false] X with
    | some Y =>
      if True then some ([false, false, false, false], false, Y, ([false, false, true, true, false, true, false, true, false, true]).length + (lv + 0), val ([false, false, true, true, false, true, false, true, false, true]) + 2 ^ ([false, false, true, true, false, true, false, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_0101_ok : Sound f_1001h5_0101 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_0101 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_0101  Y Ltop v R0 
        refine ⟨([false, false, true, true, false, true, false, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_1101 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, false, true, true] X with
    | some Y =>
      if True then some ([false, false, false, true], false, Y, ([true, true, false, true, false, true, false, true, false, true]).length + (lv + 0), val ([true, true, false, true, false, true, false, true, false, true]) + 2 ^ ([true, true, false, true, false, true, false, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_1101_ok : Sound f_1001h5_1101 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_1101 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_1101  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, true, false, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_00111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, true, true, false, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false], true, Y, ([true, true, true, true, true, true, true, false, true]).length + (lv + 4), val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 4 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_00111_ok : Sound f_1001h5_00111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_00111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_00111  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_010111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, true, true, false, true, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, false], false, Y, ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4), val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 4 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_010111_ok : Sound f_1001h5_010111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_010111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_010111  Y Ltop v R0 hc
        refine ⟨([false, false, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h5_110111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = false then
    match stripL [true, true, true, false, true, true] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4), val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 4 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h5_110111_ok : Sound f_1001h5_110111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h5_110111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h5_110111  Y Ltop v R0 hc
        refine ⟨([true, true, false, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_oo (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match matchRun true 5 [false, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false], true, Y, (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4), val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_oo_ok : Sound f_1001h7_oo := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_oo at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_oo r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_e0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match matchRun true 4 [false, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 0) ≤ vv then some ([false, false, false, false], false, Y, (rf (5 * r + 9) true ++ [false, true]).length + (lv + 4), val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 4 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_e0_ok : Sound f_1001h7_e0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_e0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_e0 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 9) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_e1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match matchRun true 4 [false, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 0) ≤ vv then some ([false, false, false, true], false, Y, ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4), val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 4 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_e1_ok : Sound f_1001h7_e1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_e1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_e1 r Y Ltop v R0 hc
        refine ⟨([false] ++ rf (5 * r + 8) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_o0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match matchRun true 5 [false, true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false, false], false, Y, ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4), val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_o0_ok : Sound f_1001h7_o0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_o0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_o0 r Y Ltop v R0 hc
        refine ⟨([false, false] ++ rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_o1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match matchRun true 5 [false, true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4), val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * (16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_o1_ok : Sound f_1001h7_o1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_o1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_o1 r Y Ltop v R0 hc
        refine ⟨([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_00 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [false, false] X with
    | some Y =>
      if True then some ([false, false, false, false], true, Y, ([true, true, true, false, false]).length + (lv + 0), val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_00_ok : Sound f_1001h7_00 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_00 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_00  Y Ltop v R0 
        refine ⟨([true, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_10 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [false, true] X with
    | some Y =>
      if True then some ([false, false, false, true], true, Y, ([false, true, true, false, false]).length + (lv + 0), val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_10_ok : Sound f_1001h7_10 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_10 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_10  Y Ltop v R0 
        refine ⟨([false, true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_001 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, false, false] X with
    | some Y =>
      if True then some ([false, false, false], true, Y, ([true, true, false, true, false, true, false, false]).length + (lv + 0), val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_001_ok : Sound f_1001h7_001 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_001 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_001  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_0011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, true, false, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, false], false, Y, ([true, true, true, true, false, true]).length + (lv + 4), val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_0011_ok : Sound f_1001h7_0011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_0011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_0011  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_1011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, true, false, true] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, true], false, Y, ([false, true, true, true, false, true]).length + (lv + 4), val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_1011_ok : Sound f_1001h7_1011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_1011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_1011  Y Ltop v R0 hc
        refine ⟨([false, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_0101 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, false, true, false] X with
    | some Y =>
      if True then some ([false, false, false, false], false, Y, ([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0), val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_0101_ok : Sound f_1001h7_0101 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_0101 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_0101  Y Ltop v R0 
        refine ⟨([false, false, true, true, false, true, false, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_1101 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, false, true, true] X with
    | some Y =>
      if True then some ([false, false, false, true], false, Y, ([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0), val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1001h7_1101_ok : Sound f_1001h7_1101 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_1101 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_1101  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, true, false, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_00111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, true, true, false, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false], true, Y, ([true, true, true, true, true, true, true, false, true]).length + (lv + 4), val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_1001h7_00111_ok : Sound f_1001h7_00111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_00111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_00111  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_010111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, true, true, false, true, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, false], false, Y, ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4), val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_1001h7_010111_ok : Sound f_1001h7_010111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_010111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_010111  Y Ltop v R0 hc
        refine ⟨([false, false, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1001h7_110111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, false, false, true] ∧ h = true then
    match stripL [true, true, true, false, true, true] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4), val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * (16 * vv + 0 * 1 + 0 - (0 * 1 + 4)))
      else none
    | none => none
  else none

theorem f_1001h7_110111_ok : Sound f_1001h7_110111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1001h7_110111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1001h7_110111  Y Ltop v R0 hc
        refine ⟨([true, true, false, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_oo (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match matchRun true 5 [false, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 2) ≤ vv then some ([false, false, false], true, Y, (rf (5 * r + 12) true ++ [false, true]).length + (lv + 3), val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * (8 * vv + 0 * 2 ^ (2 * r) + 2 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_11h7_oo_ok : Sound f_11h7_oo := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_oo at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_oo r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_e0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match matchRun true 4 [false, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false, false], false, Y, (rf (5 * r + 9) true ++ [false, true]).length + (lv + 3), val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * (8 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_11h7_e0_ok : Sound f_11h7_e0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_e0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_e0 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 9) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_e1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match matchRun true 4 [false, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 1) ≤ vv then some ([false, false, false, true], false, Y, ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 3), val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * (8 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_11h7_e1_ok : Sound f_11h7_e1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_e1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_e1 r Y Ltop v R0 hc
        refine ⟨([false] ++ rf (5 * r + 8) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_o0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match matchRun true 5 [false, true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 2) ≤ vv then some ([false, false, false, false], false, Y, ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 3), val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * (8 * vv + 0 * 2 ^ (2 * r) + 2 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_11h7_o0_ok : Sound f_11h7_o0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_o0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_o0 r Y Ltop v R0 hc
        refine ⟨([false, false] ++ rf (5 * r + 12) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_o1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match matchRun true 5 [false, true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 2) ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 3), val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * (8 * vv + 0 * 2 ^ (2 * r) + 2 - (32 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_11h7_o1_ok : Sound f_11h7_o1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_o1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_o1 r Y Ltop v R0 hc
        refine ⟨([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_00 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [false, false] X with
    | some Y =>
      if True then some ([false, false, false, false], true, Y, ([true, true, false, false]).length + (lv + 0), val ([true, true, false, false]) + 2 ^ ([true, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_11h7_00_ok : Sound f_11h7_00 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_00 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_00  Y Ltop v R0 
        refine ⟨([true, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_10 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [false, true] X with
    | some Y =>
      if True then some ([false, false, false, true], true, Y, ([false, true, false, false]).length + (lv + 0), val ([false, true, false, false]) + 2 ^ ([false, true, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_11h7_10_ok : Sound f_11h7_10 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_10 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_10  Y Ltop v R0 
        refine ⟨([false, true, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_001 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, false, false] X with
    | some Y =>
      if True then some ([false, false, false], true, Y, ([true, true, false, true, false, false, false]).length + (lv + 0), val ([true, true, false, true, false, false, false]) + 2 ^ ([true, true, false, true, false, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_11h7_001_ok : Sound f_11h7_001 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_001 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_001  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_0011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, true, false, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, false], false, Y, ([true, true, true, true, false, true]).length + (lv + 3), val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * (8 * vv + 0 * 1 + 0 - (0 * 1 + 2)))
      else none
    | none => none
  else none

theorem f_11h7_0011_ok : Sound f_11h7_0011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_0011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_0011  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_1011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, true, false, true] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, true], false, Y, ([false, true, true, true, false, true]).length + (lv + 3), val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * (8 * vv + 0 * 1 + 0 - (0 * 1 + 2)))
      else none
    | none => none
  else none

theorem f_11h7_1011_ok : Sound f_11h7_1011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_1011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_1011  Y Ltop v R0 hc
        refine ⟨([false, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_0101 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, false, true, false] X with
    | some Y =>
      if True then some ([false, false, false, false], false, Y, ([false, false, true, true, false, true, false, false, false]).length + (lv + 0), val ([false, false, true, true, false, true, false, false, false]) + 2 ^ ([false, false, true, true, false, true, false, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_11h7_0101_ok : Sound f_11h7_0101 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_0101 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_0101  Y Ltop v R0 
        refine ⟨([false, false, true, true, false, true, false, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_1101 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, false, true, true] X with
    | some Y =>
      if True then some ([false, false, false, true], false, Y, ([true, true, false, true, false, true, false, false, false]).length + (lv + 0), val ([true, true, false, true, false, true, false, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false, false]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_11h7_1101_ok : Sound f_11h7_1101 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_1101 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_1101  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, true, false, false, false]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_00111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, true, true, false, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false], true, Y, ([true, true, true, true, true, true, true, false, true]).length + (lv + 3), val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * (8 * vv + 0 * 1 + 0 - (0 * 1 + 6)))
      else none
    | none => none
  else none

theorem f_11h7_00111_ok : Sound f_11h7_00111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_00111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_00111  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_010111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, true, true, false, true, false] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, false], false, Y, ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 3), val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * (8 * vv + 0 * 1 + 0 - (0 * 1 + 6)))
      else none
    | none => none
  else none

theorem f_11h7_010111_ok : Sound f_11h7_010111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_010111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_010111  Y Ltop v R0 hc
        refine ⟨([false, false, true, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_11h7_110111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true, true] ∧ h = true then
    match stripL [true, true, true, false, true, true] X with
    | some Y =>
      if 1 ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 3), val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * (8 * vv + 0 * 1 + 0 - (0 * 1 + 6)))
      else none
    | none => none
  else none

theorem f_11h7_110111_ok : Sound f_11h7_110111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_11h7_110111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_11h7_110111  Y Ltop v R0 hc
        refine ⟨([true, true, false, true, true, true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_e (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match matchRun false 2 [true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 3) ≤ vv then some ([false, false, false], true, Y, (rf (5 * r + 7) true ++ [false, true]).length + (lv + 0), val (rf (5 * r + 7) true ++ [false, true]) + 2 ^ (rf (5 * r + 7) true ++ [false, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1h5_e_ok : Sound f_1h5_e := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_e at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_e r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 7) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_o0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match matchRun false 3 [true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 4) ≤ vv then some ([false, false, false, false], false, Y, (rf (5 * r + 9) true ++ [false, true]).length + (lv + 0), val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1h5_o0_ok : Sound f_1h5_o0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_o0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_o0 r Y Ltop v R0 hc
        refine ⟨(rf (5 * r + 9) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_o1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match matchRun false 3 [true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 4) ≤ vv then some ([false, false, false, true], false, Y, ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 0), val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1h5_o1_ok : Sound f_1h5_o1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_o1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_o1 r Y Ltop v R0 hc
        refine ⟨([false] ++ rf (5 * r + 8) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_e0 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match matchRun false 2 [true, true, false] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 3) ≤ vv then some ([false, false, false, false], false, Y, ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length + (lv + 0), val ([false, false] ++ rf (5 * r + 7) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1h5_e0_ok : Sound f_1h5_e0 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_e0 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_e0 r Y Ltop v R0 hc
        refine ⟨([false, false] ++ rf (5 * r + 7) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_e1 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match matchRun false 2 [true, true, true] X with
    | some (r, Y) =>
      if 2 ^ (2 * r + 3) ≤ vv then some ([false, false, false, true], false, Y, ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length + (lv + 0), val ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length * (1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0)))
      else none
    | none => none
  else none

theorem f_1h5_e1_ok : Sound f_1h5_e1 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_e1 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i r Y hm
      have hX := matchRun_ok _ _ _ _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_e1 r Y Ltop v R0 hc
        refine ⟨([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals generalize 2 ^ (2 * r) = Q at *
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_01 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match stripL [true, false] X with
    | some Y =>
      if True then some ([false, false, false], true, Y, ([true, true, false, true]).length + (lv + 0), val ([true, true, false, true]) + 2 ^ ([true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1h5_01_ok : Sound f_1h5_01 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_01 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_01  Y Ltop v R0 
        refine ⟨([true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_010 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match stripL [false, true, false] X with
    | some Y =>
      if 2 ≤ vv then some ([false, false, false, false], false, Y, ([true, true, true, true, false, true]).length + (lv + 0), val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 2)))
      else none
    | none => none
  else none

theorem f_1h5_010_ok : Sound f_1h5_010 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_010 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_010  Y Ltop v R0 hc
        refine ⟨([true, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_110 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match stripL [false, true, true] X with
    | some Y =>
      if 2 ≤ vv then some ([false, false, false, true], false, Y, ([false, true, true, true, false, true]).length + (lv + 0), val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 2)))
      else none
    | none => none
  else none

theorem f_1h5_110_ok : Sound f_1h5_110 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_110 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_110  Y Ltop v R0 hc
        refine ⟨([false, true, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_011 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match stripL [true, true, false] X with
    | some Y =>
      if True then some ([false, false, false, false], false, Y, ([false, false, true, true, false, true]).length + (lv + 0), val ([false, false, true, true, false, true]) + 2 ^ ([false, false, true, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1h5_011_ok : Sound f_1h5_011 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_011 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_011  Y Ltop v R0 
        refine ⟨([false, false, true, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H

def f_1h5_111 (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  if S = [true] ∧ h = false then
    match stripL [true, true, true] X with
    | some Y =>
      if True then some ([false, false, false, true], false, Y, ([true, true, false, true, false, true]).length + (lv + 0), val ([true, true, false, true, false, true]) + 2 ^ ([true, true, false, true, false, true]).length * (1 * vv + 0 * 1 + 0 - (0 * 1 + 0)))
      else none
    | none => none
  else none

theorem f_1h5_111_ok : Sound f_1h5_111 := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_1h5_111 at H
  split at H
  · rename_i hS
    obtain ⟨rfl, rfl⟩ := hS
    split at H
    · rename_i Y hm
      have hX := stripL_ok _ _ _ hm
      subst hX
      split at H
      · rename_i hc
        simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
        obtain ⟨z, hzl, hzv, hR⟩ := step_1h5_111  Y Ltop v R0 
        refine ⟨([true, true, false, true, false, true]) ++ z, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · rw [val_append]; congr 2
          all_goals omega
        · simpa only [ccfg, hdr, List.append_assoc] using hR
      · cases H
    · cases H
  · cases H


/-- every step, the tick first -/
def fams : List (List Bool → Bool → List Bool → Nat → Nat → Option Out) := [f_tick, f_0001h5_z0_v0, f_0001h5_z0_v1, f_0001h5_z1, f_0001h5_a0_v0, f_0001h5_a0_v1, f_0001h5_a1_v0, f_0001h5_a1_v1, f_0001h5_01_v0, f_0001h5_01_v1, f_0001h5_11, f_0001h5_0010_v0, f_0001h5_0010_v1, f_0001h5_1010_v0, f_0001h5_1010_v1, f_0001h5_c, f_0001h5_c1, f_0001h7_z0_v0, f_0001h7_z0_v1, f_0001h7_z1, f_0001h7_a0_v0, f_0001h7_a0_v1, f_0001h7_a1_v0, f_0001h7_a1_v1, f_0001h7_01_v0, f_0001h7_01_v1, f_0001h7_11, f_0001h7_0010_v0, f_0001h7_0010_v1, f_0001h7_1010_v0, f_0001h7_1010_v1, f_0001h7_c, f_0001h7_c1, f_001h7_e, f_001h7_o0, f_001h7_o1, f_001h7_e0, f_001h7_e1, f_001h7_01, f_001h7_010, f_001h7_110, f_001h7_011, f_001h7_111, f_1001h5_oo, f_1001h5_e0, f_1001h5_e1, f_1001h5_o0, f_1001h5_o1, f_1001h5_00, f_1001h5_10, f_1001h5_001, f_1001h5_0011, f_1001h5_1011, f_1001h5_0101, f_1001h5_1101, f_1001h5_00111, f_1001h5_010111, f_1001h5_110111, f_1001h7_oo, f_1001h7_e0, f_1001h7_e1, f_1001h7_o0, f_1001h7_o1, f_1001h7_00, f_1001h7_10, f_1001h7_001, f_1001h7_0011, f_1001h7_1011, f_1001h7_0101, f_1001h7_1101, f_1001h7_00111, f_1001h7_010111, f_1001h7_110111, f_11h7_oo, f_11h7_e0, f_11h7_e1, f_11h7_o0, f_11h7_o1, f_11h7_00, f_11h7_10, f_11h7_001, f_11h7_0011, f_11h7_1011, f_11h7_0101, f_11h7_1101, f_11h7_00111, f_11h7_010111, f_11h7_110111, f_1h5_e, f_1h5_o0, f_1h5_o1, f_1h5_e0, f_1h5_e1, f_1h5_01, f_1h5_010, f_1h5_110, f_1h5_011, f_1h5_111]

theorem fams_sound : ∀ f ∈ fams, Sound f := by
  intro f hf
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f_tick_ok
  · exact f_0001h5_z0_v0_ok
  · exact f_0001h5_z0_v1_ok
  · exact f_0001h5_z1_ok
  · exact f_0001h5_a0_v0_ok
  · exact f_0001h5_a0_v1_ok
  · exact f_0001h5_a1_v0_ok
  · exact f_0001h5_a1_v1_ok
  · exact f_0001h5_01_v0_ok
  · exact f_0001h5_01_v1_ok
  · exact f_0001h5_11_ok
  · exact f_0001h5_0010_v0_ok
  · exact f_0001h5_0010_v1_ok
  · exact f_0001h5_1010_v0_ok
  · exact f_0001h5_1010_v1_ok
  · exact f_0001h5_c_ok
  · exact f_0001h5_c1_ok
  · exact f_0001h7_z0_v0_ok
  · exact f_0001h7_z0_v1_ok
  · exact f_0001h7_z1_ok
  · exact f_0001h7_a0_v0_ok
  · exact f_0001h7_a0_v1_ok
  · exact f_0001h7_a1_v0_ok
  · exact f_0001h7_a1_v1_ok
  · exact f_0001h7_01_v0_ok
  · exact f_0001h7_01_v1_ok
  · exact f_0001h7_11_ok
  · exact f_0001h7_0010_v0_ok
  · exact f_0001h7_0010_v1_ok
  · exact f_0001h7_1010_v0_ok
  · exact f_0001h7_1010_v1_ok
  · exact f_0001h7_c_ok
  · exact f_0001h7_c1_ok
  · exact f_001h7_e_ok
  · exact f_001h7_o0_ok
  · exact f_001h7_o1_ok
  · exact f_001h7_e0_ok
  · exact f_001h7_e1_ok
  · exact f_001h7_01_ok
  · exact f_001h7_010_ok
  · exact f_001h7_110_ok
  · exact f_001h7_011_ok
  · exact f_001h7_111_ok
  · exact f_1001h5_oo_ok
  · exact f_1001h5_e0_ok
  · exact f_1001h5_e1_ok
  · exact f_1001h5_o0_ok
  · exact f_1001h5_o1_ok
  · exact f_1001h5_00_ok
  · exact f_1001h5_10_ok
  · exact f_1001h5_001_ok
  · exact f_1001h5_0011_ok
  · exact f_1001h5_1011_ok
  · exact f_1001h5_0101_ok
  · exact f_1001h5_1101_ok
  · exact f_1001h5_00111_ok
  · exact f_1001h5_010111_ok
  · exact f_1001h5_110111_ok
  · exact f_1001h7_oo_ok
  · exact f_1001h7_e0_ok
  · exact f_1001h7_e1_ok
  · exact f_1001h7_o0_ok
  · exact f_1001h7_o1_ok
  · exact f_1001h7_00_ok
  · exact f_1001h7_10_ok
  · exact f_1001h7_001_ok
  · exact f_1001h7_0011_ok
  · exact f_1001h7_1011_ok
  · exact f_1001h7_0101_ok
  · exact f_1001h7_1101_ok
  · exact f_1001h7_00111_ok
  · exact f_1001h7_010111_ok
  · exact f_1001h7_110111_ok
  · exact f_11h7_oo_ok
  · exact f_11h7_e0_ok
  · exact f_11h7_e1_ok
  · exact f_11h7_o0_ok
  · exact f_11h7_o1_ok
  · exact f_11h7_00_ok
  · exact f_11h7_10_ok
  · exact f_11h7_001_ok
  · exact f_11h7_0011_ok
  · exact f_11h7_1011_ok
  · exact f_11h7_0101_ok
  · exact f_11h7_1101_ok
  · exact f_11h7_00111_ok
  · exact f_11h7_010111_ok
  · exact f_11h7_110111_ok
  · exact f_1h5_e_ok
  · exact f_1h5_o0_ok
  · exact f_1h5_o1_ok
  · exact f_1h5_e0_ok
  · exact f_1h5_e1_ok
  · exact f_1h5_01_ok
  · exact f_1h5_010_ok
  · exact f_1h5_110_ok
  · exact f_1h5_011_ok
  · exact f_1h5_111_ok

def stepW (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  fams.findSome? (fun f => f S h X lv vv)

theorem stepW_ok : Sound stepW := by
  intro S h X lv vv o H
  obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some H
  exact fams_sound f hf S h X lv vv o he

/-- The walk: steps until the suffix is empty.  Result: (header, unread digits, length of V, value of V). -/
def W : Nat → List Bool → Bool → List Bool → Nat → Nat → Option (Bool × List Bool × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | _ + 1, [], h, X, lv, vv => some (h, X, lv, vv)
  | fuel + 1, b :: S, h, X, lv, vv =>
    match stepW (b :: S) h X lv vv with
    | some o => W fuel o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2
    | none => none

theorem W_ok : ∀ (fuel : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (h' : Bool) (X' : List Bool)
    (lv' vv' : Nat), W fuel S h X lv vv = some (h', X', lv', vv') →
    ∀ (v : List Bool), v.length = lv → val v = vv → ∀ (Ltop R0 : Tape),
      ∃ z : List Bool, z.length = lv' ∧ val z = vv' ∧ Reach (ccfg S h X Ltop v R0) (ccfg [] h' X' Ltop z R0)
  | 0, _, _, _, _, _, _, _, _, _, H => by simp [W] at H
  | fuel + 1, [], h, X, lv, vv, h', X', lv', vv', H => by
    intro v hl hv Ltop R0
    simp only [W, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl, rfl, rfl⟩ := H
    exact ⟨v, hl, hv, ⟨0, rfl⟩⟩
  | fuel + 1, b :: S, h, X, lv, vv, h', X', lv', vv', H => by
    intro v hl hv Ltop R0
    simp only [W] at H
    split at H
    · rename_i o ho
      obtain ⟨z1, hl1, hv1, hR1⟩ := stepW_ok _ _ _ _ _ o ho v hl hv Ltop R0
      obtain ⟨z2, hl2, hv2, hR2⟩ := W_ok fuel _ _ _ _ _ h' X' lv' vv' H z1 hl1 hv1 Ltop R0
      exact ⟨z2, hl2, hv2, hR1.trans hR2⟩
    · cases H

end H49767

