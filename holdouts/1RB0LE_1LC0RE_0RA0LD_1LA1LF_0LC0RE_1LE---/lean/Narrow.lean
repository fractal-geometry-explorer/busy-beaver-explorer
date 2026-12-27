import StageWide

/-! # Changes of stage on chains with short and empty words, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

Written by `py/narrow_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

`cwave` and `stage_wide` ask for Q of at least 2 and P of at least 3 digits in every item.  In the real runs most changes
of stage have shorter words, most often an empty R at the end of the chain.  Here the return in C is followed again with a
weaker conclusion: it leaves the chain in A (`WT`, `WD`), and what it leaves of the first Q begins with zero digits
(`hq`).  That is all the rest of the change needs, and it holds for words P that are empty or all ones of any length. -/

namespace H64715
open TM

/-- The visit in B of the token `10` before `T` comes back in A and leaves `10`. -/
def WT (T : Tape) : Prop := ∃ T', Vis .B (app [true, false] T) .A (app [true, false] T')
/-- The visit in B of an item comes back in A (an item in phase a = 1). -/
def WD (D : Tape) : Prop := ∃ D', Vis .B D .A D'

/-- The phase a of an item: Q is `1…1`, `01…1` or `101…1`. -/
inductive Na where
  | one | two | three
  deriving DecidableEq

/-- P at the change of stage: empty, or `1^(m+1)` (b = 1), `0 1^(m+1)` (b = 2), `1 0 1^(m+1)` (b = 3). -/
inductive Np where
  | nil
  | ones (m : Nat)
  | two (m : Nat)
  | three (m : Nat)
  deriving DecidableEq

/-- An item: Q has v + 1 digits (a = 1, 2) or v + 2 (a = 3). -/
structure NItem where
  a : Na
  v : Nat
  p : Np

def qT : Na → Nat → Tape → Tape
  | .one, v, Y => rep (v + 1) [false, true, false, true] Y
  | .two, v, Y => app [false, false, false, true] (rep v [false, true, false, true] Y)
  | .three, v, Y => app [false, true, false, true, false, false, false, true] (rep v [false, true, false, true] Y)

def pT : Np → Tape → Tape
  | .nil, T => T
  | .ones m, T => rep (m + 1) [true, false, true, false] T
  | .two m, T => app [true, false, false, false] (rep (m + 1) [true, false, true, false] T)
  | .three m, T => app [true, false, true, false, true, false, false, false] (rep (m + 1) [true, false, true, false] T)

def itemN (x : NItem) (T : Tape) : Tape := app [true, true] (qT x.a x.v (app [false, true] (pT x.p T)))

/-- The items, each with the `10` before it, then blank tape.  The last item's P is R. -/
def chainN : List NItem → Tape
  | [] => blank
  | x :: xs => app [true, false] (itemN x (chainN xs))

/-- The digits 1 of Q when it wraps. -/
def NItem.ones (x : NItem) : Nat := match x.a with
  | .three => x.v + 2
  | _ => x.v + 1

/-- For b = 2, 3 the top digit of Q takes part in the return of P. -/
def lo : Np → Nat
  | .two _ => 1
  | .three _ => 1
  | _ => 0

/-- An empty P stands at the end of the chain or before an item in phase a = 1. -/
def nilOk : Np → List NItem → Prop
  | .nil, y :: _ => y.a = .one
  | _, _ => True

/-- What an item after the first may be. -/
def okItem (x : NItem) (xs : List NItem) : Prop := nilOk x.p xs ∧ lo x.p < x.ones

def okChain : List NItem → Prop
  | [] => True
  | x :: xs => okItem x xs ∧ okChain xs

/-! ## The return, item by item -/

theorem wt_blank : WT blank := ⟨_, last_top⟩

/-- After Q: the block `01` and P, visited in A by the increment of Q that wraps it. -/
def WY (Y : Tape) : Prop := Vis .E Y .C Y ∧ ∃ Z, Vis .A Y .E (app [false, true] Z)

theorem wy_ones {T : Tape} (h : WT T) (m : Nat) : WY (app [false, true] (rep (m + 1) [true, false, true, false] T)) := by
  obtain ⟨T', hT⟩ := h
  exact ⟨v_E_01_none, _, cw1 hT m⟩

theorem wy_nil_blank : WY (app [false, true] blank) := by
  have h1 : Vis .E (cons false (cons false blank)) .C (cons false (cons false blank)) := v_E_00_none
  have h2 : Vis .A (cons false (cons false blank)) .D (cons false (cons true blank)) := v_A_00_none
  rw [show cons false (cons false blank) = blank by rw [cons_false_blank, cons_false_blank]] at h1 h2
  exact ⟨v_E_01_none, _, v_A_01_EcAd h1 h2⟩

theorem wy_nil {D : Tape} (h : WD D) : WY (app [false, true] (app [true, false] D)) := by
  obtain ⟨D', hD⟩ := h
  exact ⟨v_E_01_none, _, v_A_01_EcAd (v_E_10_Ba hD) v_A_00_none⟩

theorem wy_three {T : Tape} (h : WT T) (m : Nat) :
    WY (app [false, true, false, true] (app [false, true] (pT (.three m) T))) := by
  obtain ⟨T', hT⟩ := h
  exact ⟨v_E_01_none, _, top3 hT m⟩

theorem wy_two {T : Tape} (h : WT T) (m : Nat) : WY (app [false, true, false, true] (app [false, true] (pT (.two m) T))) := by
  obtain ⟨T', hT⟩ := h
  exact ⟨v_E_01_none, _, top2 hT m⟩

/-- The increment of Q that wraps it: every digit `0101` is left as `0100`, then `01` stands. -/
theorem wy_q {Y : Tape} (h : WY Y) (n : Nat) : ∃ Z, Vis .A (rep n [false, true, false, true] Y) .E
    (rep n [false, true, false, false] (app [false, true] Z)) := by
  obtain ⟨hE, Z, hA⟩ := h
  cases n with
  | zero => exact ⟨Z, hA⟩
  | succ n => exact ⟨Z, qw n hE hA⟩

theorem zeros_front (n : Nat) (Z : Tape) :
    cons false (cons false (rep n [false, true, false, false] (app [false, true] Z))) = rep (n + 1) [false, false, false, true] Z := by
  tnorm

/-- What the induction proves of the items after the first. -/
def Good' (xs : List NItem) : Prop :=
  WT (chainN xs) ∧ ∀ x ys, xs = x :: ys → x.a = .one → WD (itemN x (chainN ys))

theorem hq {x : NItem} {xs : List NItem} (h1 : nilOk x.p xs) (G : Good' xs) (n : Nat) (hn : lo x.p < n) :
    ∃ Z, Vis .A (rep n [false, true, false, true] (app [false, true] (pT x.p (chainN xs)))) .E
      (rep (n - lo x.p) [false, true, false, false] (app [false, true] Z)) := by
  obtain ⟨a, v, p⟩ := x
  cases p with
  | nil =>
    cases xs with
    | nil => exact wy_q wy_nil_blank n
    | cons y ys => exact wy_q (wy_nil (G.2 y ys rfl h1)) n
  | ones m => exact wy_q (wy_ones G.1 m) n
  | two m =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [lo] at hn; omega⟩
    obtain ⟨Z, h⟩ := wy_q (wy_two G.1 m) k
    exact ⟨Z, by rw [← rep_app_comm]; exact h⟩
  | three m =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [lo] at hn; omega⟩
    obtain ⟨Z, h⟩ := wy_q (wy_three G.1 m) k
    exact ⟨Z, by rw [← rep_app_comm]; exact h⟩

theorem wd_one {x : NItem} {xs : List NItem} (h : okItem x xs) (G : Good' xs) (ha : x.a = .one) : WD (itemN x (chainN xs)) := by
  obtain ⟨a, v, p⟩ := x
  subst ha
  obtain ⟨Z, hQ⟩ := hq h.1 G (v + 1) h.2
  obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := h.2; simp only [NItem.ones] at this; omega⟩
  simp only [e] at hQ
  exact ⟨_, item_a1 (Y := cons false (cons true (rep v [false, true, false, true] _))) hQ⟩

theorem good : ∀ xs : List NItem, okChain xs → Good' xs
  | [], _ => ⟨wt_blank, fun _ _ e => by cases e⟩
  | x :: xs, h => by
    have G := good xs h.2
    have ho := h.1
    refine ⟨?_, fun y ys e ha => by cases e; exact wd_one ho G ha⟩
    obtain ⟨a, v, p⟩ := x
    cases a with
    | one =>
      obtain ⟨D', hD⟩ := wd_one ho G rfl
      exact ⟨_, nb_a1 hD⟩
    | two =>
      obtain ⟨Z, hQ⟩ := hq ho.1 G (v + 1) ho.2
      obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := ho.2; simp only [NItem.ones] at this; omega⟩
      simp only [e] at hQ
      have hD := vis_out (item_a2 hQ) (zeros_front (k + 1) Z)
      exact ⟨_, nb_a2 hD (v_E_11_EcAdEcAd v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0))⟩
    | three =>
      obtain ⟨Z, hQ⟩ := hq ho.1 G (v + 2) ho.2
      obtain ⟨k, e⟩ : ∃ k, v + 2 - lo p = k + 1 := ⟨v + 1 - lo p, by have := ho.2; simp only [NItem.ones] at this; omega⟩
      simp only [e] at hQ
      have h3 := vis_out (item_a3_wave hQ) (zeros_front (k + 1) Z)
      exact ⟨_, nb_a3 item_a3_first v_E_01_none h3 v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0)⟩

/-! ## The first item and the event -/

/-- **A change of stage on a chain with short and empty words reaches another event.**  `okChain`: the items after the first
have P empty (at the end or before an item with a = 1), all ones of any length, or in phase b = 3 with at least 3
digits, or in phase b = 2 with at least 2; `hw`: the first Q leaves 2 zero digits. -/
theorem stage_narrow (BL : Tape) {us : List LU} (g : Good us) (x : NItem) (xs : List NItem) (h : okChain xs) (h1 : nilOk x.p xs)
    (hw : 2 + lo x.p ≤ (match x.a with | .one => x.v + 1 | .two => x.v + 2 | .three => x.v + 3)) :
    REp ⟨cons false (lenc BL us), cons false (itemN x (chainN xs)), .A⟩ := by
  have G := good xs h
  obtain ⟨a, v, p⟩ := x
  have hl : lo p ≤ 1 := by cases p <;> simp [lo]
  cases a with
  | one =>
    simp only at hw
    obtain ⟨Z, hQ⟩ := hq h1 G (v + 1) (show lo p < v + 1 by omega)
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 2 := ⟨v + 1 - lo p - 2, by omega⟩
    simp only [e] at hQ
    have hD := item_a1 (Y := cons false (cons true (rep v [false, true, false, true] _))) hQ
    obtain ⟨t, c⟩ := hD true (cons false (lenc BL us))
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemN ⟨.one, v, p⟩ (chainN xs)), .A⟩ =
        some ⟨cons true (cons false (lenc BL us)), itemN ⟨.one, v, p⟩ (chainN xs), .B⟩ := rfl
    refine REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) ?_
    have z : app [false, false] (rep (k + 1) [false, true, false, false] (app [false, true] Z)) =
        app [false, false, false, true, false, false, false, true] (rep k [false, false, false, true] Z) := by
      have := zeros_front (k + 1) Z
      exact this
    exact (show app [true, false, true, true] (app [false, false] (rep (k + 1) [false, true, false, false] (app [false, true] Z))) =
      app [true, false, true, true, false, false, false, true, false, false, false, true] (rep k [false, false, false, true] Z) by rw [z]; rfl) ▸ walk_A g BL _
  | two =>
    simp only at hw
    obtain ⟨Z, hQ⟩ := hq h1 G (v + 1) (show lo p < v + 1 by omega)
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p + 1 = k + 2 := ⟨v + 2 - lo p - 2, by omega⟩
    have hD := vis_out (item_a2 hQ) (zeros_front (v + 1 - lo p) Z)
    simp only [e] at hD
    obtain ⟨t, c⟩ := hD true (cons false (lenc BL us))
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemN ⟨.two, v, p⟩ (chainN xs)), .A⟩ =
        some ⟨cons true (cons false (lenc BL us)), itemN ⟨.two, v, p⟩ (chainN xs), .B⟩ := rfl
    refine REp.of (steps_seq trans s0 c) (fun e => by cases congrArg TM.Cfg.st e) ?_
    exact walk_D2 g BL _
  | three =>
    simp only at hw
    obtain ⟨Z, hQ⟩ := hq h1 G (v + 2) (show lo p < v + 2 by omega)
    obtain ⟨k, e⟩ : ∃ k, v + 2 - lo p + 1 = k + 2 := ⟨v + 3 - lo p - 2, by omega⟩
    have hD := vis_out (item_a3_wave hQ) (zeros_front (v + 2 - lo p) Z)
    simp only [e] at hD
    have v1 : Vis .B (itemN ⟨.three, v, p⟩ (chainN xs)) .E (app [false, true, false, true, false, true, false, true, false, true]
        (rep v [false, true, false, true] (app [false, true] (pT p (chainN xs))))) := item_a3_first
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemN ⟨.three, v, p⟩ (chainN xs)), .A⟩ =
        some ⟨cons true (cons false (lenc BL us)), itemN ⟨.three, v, p⟩ (chainN xs), .B⟩ := rfl
    obtain ⟨t1, c1⟩ := v1 true (cons false (lenc BL us))
    have s1 : steps 1 ⟨cons false (lenc BL us), cons true (app [false, true, false, true, false, true, false, true, false, true]
        (rep v [false, true, false, true] (app [false, true] (pT p (chainN xs))))), .E⟩ = some ⟨cons false (cons false (lenc BL us)), _, .E⟩ := rfl
    have v2 : Vis .E (app [false, true, false, true, false, true, false, true, false, true]
        (rep v [false, true, false, true] (app [false, true] (pT p (chainN xs))))) .C _ := v_E_01_none
    obtain ⟨t2, c2⟩ := v2 false (cons false (lenc BL us))
    have s2 : steps 1 ⟨cons false (lenc BL us), cons false (app [false, true, false, true, false, true, false, true, false, true]
        (rep v [false, true, false, true] (app [false, true] (pT p (chainN xs))))), .C⟩ = some ⟨cons false (cons false (lenc BL us)), _, .A⟩ := rfl
    obtain ⟨t3, c3⟩ := hD false (cons false (lenc BL us))
    refine REp.of (steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 c3))))) (fun e => by cases congrArg TM.Cfg.st e) ?_
    exact walk_D3 g BL _

#print axioms stage_narrow

end H64715
