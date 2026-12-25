import Sweeps

/-!
# Both rules on words

A configuration is a word `w` over `true` (`1`) and `false` (`s`), the right half of the tape read **from its far end
towards the head**.  `conf w` is the configuration: `one` if the word ends with `s`, `ev` if it ends with `1`.
-/

set_option autoImplicit false

namespace H49956

open TM

/-- One letter of the left sweep on words: mode, letter read, giving the new mode and the letter written. -/
def md (b c : Bool) : Bool := if c then !b else b
def ot (b c : Bool) : Bool := if c then !b else b

/-- The sweep over a word: what it writes, with the last letter that every sweep writes at the end. -/
def sw : Bool → List Bool → List Bool
  | b, [] => [b]
  | b, c :: w => ot b c :: sw (md b c) w

def conf (w : List Bool) : Config :=
  match w.reverse with
  | true :: Y => ev (true :: Y)
  | false :: Y => one (false :: Y)
  | [] => one []

theorem conf_snoc (w : List Bool) (b : Bool) :
    conf (w ++ [b]) = if b then ev (b :: w.reverse) else one (b :: w.reverse) := by
  cases b <;> simp [conf]

theorem fin_conf (b : Bool) (Y : List Bool) : fin (b, b :: Y) = conf (Y.reverse ++ [b]) := by
  rw [conf_snoc]; cases b <;> simp [fin]

/-- The left sweep on tape is `sw` on words. -/
theorem swL_eq (N : List Bool) : ∀ b Y,
    fin (swL b (N.map not ++ [true, false]) Y) = conf (Y.reverse ++ sw b N) := by
  induction N with
  | nil =>
    intro b Y
    cases b
    · exact fin_conf false Y
    · exact fin_conf true Y
  | cons c N ih =>
    intro b Y
    obtain ⟨y, R, hR⟩ : ∃ y R, N.map not ++ [true, false] = y :: R := by
      cases N with
      | nil => exact ⟨_, _, rfl⟩
      | cons a N => exact ⟨_, _, rfl⟩
    have key : swL b ((c :: N).map not ++ [true, false]) Y =
        swL (md b c) (N.map not ++ [true, false]) (ot b c :: Y) := by
      rw [List.map_cons, List.cons_append, hR]
      cases b <;> cases c <;> simp [swL, md, ot]
    rw [key, ih]; simp [sw]

/-- **A crossing on words.** -/
theorem cross_word (w : List Bool) :
    Plus (conf (w ++ [false])) (conf (true :: true :: sw true (w ++ [false]))) := by
  have h := cross w.reverse
  have e : true :: ((w.reverse.map not).reverse ++ [true, true, false]) =
      (false :: (w ++ [false])).map not ++ [true, false] := by simp
  rw [e, swL_eq] at h
  rw [conf_snoc]
  simpa [sw, ot, md] using h

/-- `s` repeated. -/
abbrev zs (n : Nat) : List Bool := List.replicate n false

theorem Pass.append {P R : List Bool} (hP : Pass P) (hR : Pass R) : Pass (P ++ R) := by
  induction hP with
  | nil => exact hR
  | one _ ih => exact ih.one
  | two _ ih => exact ih.two

theorem Pass.reverse {P : List Bool} (hP : Pass P) : Pass P.reverse := by
  induction hP with
  | nil => exact .nil
  | one _ ih => simpa using ih.append (.one .nil)
  | two _ ih => simpa using ih.append (.two .nil)

theorem pass_zs (k : Nat) : Pass (zs (2 * k)) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .two ih

theorem zs_reverse (n : Nat) : (zs n).reverse = zs n := List.reverse_replicate ..

theorem sw_trues (n : Nat) (N : List Bool) : sw false (zs n ++ N) = zs n ++ sw false N := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, sw, ot, md]; simp [ih]

/-- **A round on words.** -/
theorem round_word (U N : List Bool) (k : Nat) (hN : Pass N) (hl : ∃ N₀, true :: N = N₀ ++ [true]) :
    Plus (conf (U ++ true :: zs (2 * k + 1) ++ true :: N)) (conf (U ++ zs (2 * k + 3) ++ sw false N)) := by
  obtain ⟨N₀, hN₀⟩ := hl
  have hP : Pass (N.reverse ++ true :: zs (2 * k)) := hN.reverse.append (pass_zs k).one
  have h := round (P := N.reverse ++ true :: zs (2 * k)) (W := U.reverse) (N := N.map not ++ [true, false]) (k := k)
    hP (by simp) ⟨N.map not ++ [true], by simp⟩
  have e : List.replicate (2 * k) true ++ true :: true :: (N.map not ++ [true, false]) =
      (zs (2 * k + 2) ++ N).map not ++ [true, false] := by
    simp [List.replicate_succ', List.append_assoc]
  rw [e, swL_eq, sw_trues] at h
  have e₁ : conf (U ++ true :: zs (2 * k + 1) ++ true :: N) =
      ev (N.reverse ++ true :: zs (2 * k) ++ false :: true :: U.reverse) := by
    rw [hN₀, ← List.append_assoc, conf_snoc, ite_eq_left rfl]
    have : true :: N₀.reverse = N.reverse ++ [true] := by
      have := congrArg List.reverse hN₀; simpa using this.symm
    congr 1
    rw [List.reverse_append, ← List.cons_append, this]
    have hz : false :: (zs (2 * k) ++ true :: U.reverse) = zs (2 * k) ++ false :: true :: U.reverse := by
      rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl
    simpa [List.replicate_succ'] using hz
  have e₂ : (false :: U.reverse).reverse ++ (zs (2 * k + 2) ++ sw false N) = U ++ zs (2 * k + 3) ++ sw false N := by
    simp [List.replicate_succ]
  rw [e₁, ← e₂]; exact h

/-- **A drain on words**: a run of ones before the last odd run of `s` empties into it. -/
theorem drain_word (U : List Bool) (j : Nat) : ∀ k,
    Plus (conf (U ++ List.replicate (j + 1) true ++ zs (2 * k + 1) ++ [true, true]))
      (conf (U ++ zs (2 * (k + j + 1) + 1) ++ [true, true])) := by
  induction j with
  | zero =>
    intro k
    have h := round_word U [true] k (.one .nil) ⟨[true], rfl⟩
    rw [show 2 * k + 3 = 2 * (k + 0 + 1) + 1 by omega] at h
    simpa [sw, ot, md, List.append_assoc] using h
  | succ j ih =>
    intro k
    have h := round_word (U ++ List.replicate (j + 1) true) [true] k (.one .nil) ⟨[true], rfl⟩
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega] at h
    have h₂ := ih (k + 1)
    rw [show k + 1 + j + 1 = k + (j + 1) + 1 by omega] at h₂
    refine Plus.trans ?_ h₂
    rw [List.replicate_succ' (n := j + 1)]
    simpa [sw, ot, md, List.append_assoc] using h

end H49956
