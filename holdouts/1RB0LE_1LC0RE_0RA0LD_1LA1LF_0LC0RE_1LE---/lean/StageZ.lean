import Narrow

/-! # Changes of stage with a first word Z that is not empty, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

Written by `py/narrow_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

At a change of stage Z is all ones.  The visit that wraps it goes on into the first item, comes back in A (`front`) and
passes every digit `1010` of Z in A, leaving `1000` (`nb_a1`).  So the head is back on the event cell in A, and the tape
begins in one of four ways (`Fr`).  Each is a node of the automaton of `Walk.lean`, which leads to the next event. -/

namespace H64715
open TM

/-- How the tape right of the event cell begins after the return. -/
inductive Fr : Tape → Prop where
  | a (X : Tape) : Fr (app [true, false, false, false, true, false, false] X)
  | b (X : Tape) : Fr (app [true, false, false, false, true, false, true] X)
  | c (X : Tape) : Fr (app [true, false, true, true, false, true] X)
  | d (X : Tape) : Fr (app [true, false, true, true, false, false, false, true, false, true] X)

theorem Fr.digit {X : Tape} (h : Fr X) : Fr (app [true, false, false, false] X) := by
  cases h with
  | a X => exact .a (app [false, true, false, false] X)
  | b X => exact .a (app [false, true, false, true] X)
  | c X => exact .b (app [true, false, true] X)
  | d X => exact .b (app [true, false, false, false, true, false, true] X)

/-- From the event cell in A, the tape after it beginning as in `Fr`, every left word leads to an event. -/
theorem walk_Z {us : List LU} (g : Good us) (BL : Tape) {X : Tape} (h : Fr X) :
    RE ⟨cons false (lenc BL us), cons true X, .A⟩ := by
  cases h with
  | a X => exact RE.of (t := 1) rfl ((all_E us g).r21 BL X)
  | b X => exact RE.of (t := 1) rfl ((all_E us g).r11 BL X)
  | c X => exact RE.of (t := 1) rfl ((all_E us g).r8 BL X)
  | d X => exact RE.of (t := 1) rfl ((all_E us g).r6 BL X)

/-- The last digit of Z and the first item: out in A. -/
theorem front (x : NItem) (xs : List NItem) (h : okChain (x :: xs)) :
    ∃ X, Vis .B (app [true, false, true, false] (itemN x (chainN xs))) .A X ∧ Fr X := by
  have G := good xs h.2
  have ho := h.1
  obtain ⟨a, v, p⟩ := x
  cases a with
  | one =>
    obtain ⟨Z, hQ⟩ := hq ho.1 G (v + 1) ho.2
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := ho.2; simp only [NItem.ones] at this; omega⟩
    simp only [e] at hQ
    exact ⟨_, nb_a1 (item_a1 (Y := cons false (cons true (rep v [false, true, false, true] _))) hQ), .b _⟩
  | two =>
    obtain ⟨Z, hQ⟩ := hq ho.1 G (v + 1) ho.2
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := ho.2; simp only [NItem.ones] at this; omega⟩
    simp only [e] at hQ
    have hD := vis_out (item_a2 hQ) (zeros_front (k + 1) Z)
    exact ⟨_, nb_a2 hD (v_E_11_EcAdEcAd v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0)), .d _⟩
  | three =>
    obtain ⟨Z, hQ⟩ := hq ho.1 G (v + 2) ho.2
    obtain ⟨k, e⟩ : ∃ k, v + 2 - lo p = k + 1 := ⟨v + 1 - lo p, by have := ho.2; simp only [NItem.ones] at this; omega⟩
    simp only [e] at hQ
    have h3 := vis_out (item_a3_wave hQ) (zeros_front (k + 1) Z)
    exact ⟨_, nb_a3 item_a3_first v_E_01_none h3 v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0), .d _⟩

/-- Z, all ones and not empty, and the chain. -/
theorem front_z (x : NItem) (xs : List NItem) (h : okChain (x :: xs)) (k : Nat) :
    ∃ X, Vis .B (rep (k + 1) [true, false, true, false] (itemN x (chainN xs))) .A X ∧ Fr X := by
  induction k with
  | zero => exact front x xs h
  | succ k ih =>
    obtain ⟨X, hX, f⟩ := ih
    exact ⟨_, nb_a1 hX, f.digit⟩

theorem enc_z1 (n : Nat) (X : Tape) : enc zd (List.replicate n true) X = rep n [true, false, true, false] X := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, enc, ih]; rfl

/-- **A change of stage with Z not empty reaches another event**, for Z of any length, any left words of digits and
separators, and every chain `okChain` allows.  The first item needs no more width than the others. -/
theorem stage_z (BL : Tape) {us : List LU} (g : Good us) (k : Nat) (x : NItem) (xs : List NItem) (h : okChain (x :: xs)) :
    REp ⟨cons false (lenc BL us), cons false (enc zd (List.replicate (k + 1) true) (itemN x (chainN xs))), .A⟩ := by
  rw [enc_z1]
  obtain ⟨X, hX, f⟩ := front_z x xs h k
  obtain ⟨t, c⟩ := hX true (cons false (lenc BL us))
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (rep (k + 1) [true, false, true, false] (itemN x (chainN xs))), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), rep (k + 1) [true, false, true, false] (itemN x (chainN xs)), .B⟩ := rfl
  exact REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) (walk_Z g BL f)

#print axioms stage_z

end H64715
