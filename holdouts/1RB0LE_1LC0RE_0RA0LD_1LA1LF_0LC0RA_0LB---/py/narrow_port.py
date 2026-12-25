"""Write lean/Narrow.lean and lean/StageZ.lean of the first table and four siblings: changes of stage on chains with short and empty words.

usage: python3 narrow_port.py              write the files (each needs StageWide.lean of the same folder)
       python3 narrow_port.py check N      compare the law with direct runs of N random chains and left words, each machine

`stage_narrow`: a change of stage with Z empty reaches another event, for items whose P may be empty (at the end of the chain,
or before an item with a = 1) or a word of ones of any length, and whose Q may be shorter than in `stage_wide`.
`stage_z`: the same with Z = 1...1, not empty."""
import os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import change_walk
import stage_law
from wave_port import R

A, P = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_', '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_'
# namespace, phase 2 passes the wave on, E1 = 0RE, zero digits of Q the walk reads at the start
MS = {P + '1LE---': ('H64715', True, True, 2), A + '0LE---': ('H61234', True, False, 2), A + '0LB---': ('H66280', True, False, 2),
      P + '0LA---': ('H2327', False, True, 2), '1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---': ('H43701', False, False, 3)}

LEAN = r'''import StageWide

/-! # Changes of stage on chains with short and empty words, for @M@

Written by `py/narrow_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

`cwave` and `stage_wide` ask for Q of at least 2 and P of at least 3 digits in every item.  In the real runs most changes
of stage have shorter words, most often an empty R at the end of the chain.  Here the return in C is followed again with a
weaker conclusion: it leaves the chain in A (`WT`, `WD`), and what it leaves of the first Q begins with zero digits
(`hq`).  That is all the rest of the change needs, and it holds for words P that are empty or all ones of any length. -/

namespace @NS@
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
def okItem (x : NItem) (xs : List NItem) : Prop := nilOk x.p xs ∧ lo x.p < x.ones@OKP@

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
@WYTWO@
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

theorem hq {x : NItem} {xs : List NItem} (h1 : nilOk x.p xs)@HB@ (G : Good' xs) (n : Nat) (hn : lo x.p < n) :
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
@HQTWO@
  | three m =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [lo] at hn; omega⟩
    obtain ⟨Z, h⟩ := wy_q (wy_three G.1 m) k
    exact ⟨Z, by rw [← rep_app_comm]; exact h⟩

theorem wd_one {x : NItem} {xs : List NItem} (h : okItem x xs) (G : Good' xs) (ha : x.a = .one) : WD (itemN x (chainN xs)) := by
  obtain ⟨a, v, p⟩ := x
  subst ha
  obtain ⟨Z, hQ⟩ := hq h.1@HB1@ G (v + 1) h.2@P1@
  obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := h.2@P1@; simp only [NItem.ones] at this; omega⟩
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
@GTWO@
    | three =>
      obtain ⟨Z, hQ⟩ := hq ho.1@HB1o@ G (v + 2) ho.2@P1@
      obtain ⟨k, e⟩ : ∃ k, v + 2 - lo p = k + 1 := ⟨v + 1 - lo p, by have := ho.2@P1@; simp only [NItem.ones] at this; omega⟩
      simp only [e] at hQ
      have h3 := vis_out (item_a3_wave hQ) (zeros_front (k + 1) Z)
      exact ⟨_, nb_a3 item_a3_first @N1@h3 v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0)⟩

/-! ## The first item and the event -/

/-- **A change of stage on a chain with short and empty words reaches another event.**  `okChain`: the items after the first
have P empty (at the end or before an item with a = 1), all ones of any length, or in phase b = 3 with at least 3
digits@DOCB@; `hw`: the first Q leaves @NZ@ zero digits. -/
theorem stage_narrow (BL : Tape) {us : List LU} (g : Good us) (x : NItem) (xs : List NItem) (h : okChain xs) (h1 : nilOk x.p xs)@HBF@
    (hw : @NZ@ + lo x.p ≤ (match x.a with | .one => x.v + 1 | .two => x.v + 2 | .three => x.v + 3)) :
    REp ⟨cons false (lenc BL us), cons false (itemN x (chainN xs)), .A⟩ := by
  have G := good xs h
  obtain ⟨a, v, p⟩ := x
  have hl : lo p ≤ 1 := by cases p <;> simp [lo]
  cases a with
  | one =>
    simp only at hw
    obtain ⟨Z, hQ⟩ := hq h1@HB2@ G (v + 1) (show lo p < v + 1 by omega)
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + @NZ@ := ⟨v + 1 - lo p - @NZ@, by omega⟩
    simp only [e] at hQ
    have hD := item_a1 (Y := cons false (cons true (rep v [false, true, false, true] _))) hQ
    obtain ⟨t, c⟩ := hD true (cons false (lenc BL us))
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemN ⟨.one, v, p⟩ (chainN xs)), .A⟩ =
        some ⟨cons true (cons false (lenc BL us)), itemN ⟨.one, v, p⟩ (chainN xs), .B⟩ := rfl
    refine REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) ?_
    have z : app [false, false] (rep (k + @NZ1@) [false, true, false, false] (app [false, true] Z)) =
        app [@ZEROS@] (rep k [false, false, false, true] Z) := by
      have := zeros_front (k + @NZ1@) Z
      exact this
    exact (show app [true, false, true, true] (app [false, false] (rep (k + @NZ1@) [false, true, false, false] (app [false, true] Z))) =
      app [true, false, true, true, @ZEROS@] (rep k [false, false, false, true] Z) by rw [z]; rfl) ▸ walk_A g BL _
  | two =>
    simp only at hw
    obtain ⟨Z, hQ⟩ := hq h1@HB2@ G (v + 1) (show lo p < v + 1 by omega)
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p + 1 = k + @NZ@ := ⟨v + 2 - lo p - @NZ@, by omega⟩
    have hD := vis_out (@A2@ hQ) (zeros_front (v + 1 - lo p) Z)
    simp only [e] at hD
    obtain ⟨t, c⟩ := hD true (cons false (lenc BL us))
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemN ⟨.two, v, p⟩ (chainN xs)), .A⟩ =
        some ⟨cons true (cons false (lenc BL us)), itemN ⟨.two, v, p⟩ (chainN xs), .B⟩ := rfl
    refine REp.of (steps_seq trans s0 c) (fun e => by cases congrArg TM.Cfg.st e) ?_
    exact walk_D2 g BL _
  | three =>
    simp only at hw
    obtain ⟨Z, hQ⟩ := hq h1@HB2@ G (v + 2) (show lo p < v + 2 by omega)
    obtain ⟨k, e⟩ : ∃ k, v + 2 - lo p + 1 = k + @NZ@ := ⟨v + 3 - lo p - @NZ@, by omega⟩
    have hD := vis_out (item_a3_wave hQ) (zeros_front (v + 2 - lo p) Z)
    simp only [e] at hD
    have v1 : Vis .B (itemN ⟨.three, v, p⟩ (chainN xs)) .E (app [false, true, false, true, false, true, false, true, false, true]
        (rep v [false, true, false, true] (app [false, true] (pT p (chainN xs))))) := item_a3_first
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemN ⟨.three, v, p⟩ (chainN xs)), .A⟩ =
        some ⟨cons true (cons false (lenc BL us)), itemN ⟨.three, v, p⟩ (chainN xs), .B⟩ := rfl
    obtain ⟨t1, c1⟩ := v1 true (cons false (lenc BL us))
@BOUNCE@
    obtain ⟨t3, c3⟩ := hD false (cons false (lenc BL us))
    refine REp.of (@CHAIN@) (fun e => by cases congrArg TM.Cfg.st e) ?_
    exact walk_D3 g BL _

#print axioms stage_narrow

end @NS@
'''
LEANZ = r'''import Narrow

/-! # Changes of stage with a first word Z that is not empty, for @M@

Written by `py/narrow_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

At a change of stage Z is all ones.  The visit that wraps it goes on into the first item, comes back in A (`front`) and
passes every digit `1010` of Z in A, leaving `1000` (`nb_a1`).  So the head is back on the event cell in A, and the tape
begins in one of four ways (`Fr`).  Each is a node of the automaton of `Walk.lean`, which leads to the next event. -/

namespace @NS@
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
@WALKS@

/-- The last digit of Z and the first item: out in A. -/
theorem front (x : NItem) (xs : List NItem) (h : okChain (x :: xs)) :
    ∃ X, Vis .B (app [true, false, true, false] (itemN x (chainN xs))) .A X ∧ Fr X := by
  have G := good xs h.2
  have ho := h.1
  obtain ⟨a, v, p⟩ := x
  cases a with
  | one =>
    obtain ⟨Z, hQ⟩ := hq ho.1@HB1o@ G (v + 1) ho.2@P1@
    obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := ho.2@P1@; simp only [NItem.ones] at this; omega⟩
    simp only [e] at hQ
    exact ⟨_, nb_a1 (item_a1 (Y := cons false (cons true (rep v [false, true, false, true] _))) hQ), .b _⟩
  | two =>
@FTWO@
  | three =>
    obtain ⟨Z, hQ⟩ := hq ho.1@HB1o@ G (v + 2) ho.2@P1@
    obtain ⟨k, e⟩ : ∃ k, v + 2 - lo p = k + 1 := ⟨v + 1 - lo p, by have := ho.2@P1@; simp only [NItem.ones] at this; omega⟩
    simp only [e] at hQ
    have h3 := vis_out (item_a3_wave hQ) (zeros_front (k + 1) Z)
    exact ⟨_, nb_a3 item_a3_first @N1@h3 v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0), .d _⟩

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

end @NS@
'''
FR = {'a': (1, 0, 0, 0, 1, 0, 0), 'b': (1, 0, 0, 0, 1, 0, 1), 'c': (1, 0, 1, 1, 0, 1), 'd': (1, 0, 1, 1, 0, 0, 0, 1, 0, 1)}


def walks(M):
    """The case of `walk_Z` for each beginning: the node of Walk.lean reached after one step."""
    change_walk.load(M)
    nodes, _ = change_walk.graph()
    allE = '(all_N us g).e' if change_walk.c_leads_out(nodes, _) else '(all_E us g)'
    o = []
    for c, w in FR.items():
        ks = [k for q, k in nodes if q == 'E' and all(x in (0, 1) for x in k) and ((0, 0) + w)[:len(k)] == k]
        k = max(ks, key=len)
        rest = ((0, 0) + w)[len(k):]
        T = 'X' if not rest else '(app %s X)' % change_walk.bits(rest).replace('i', 'true').replace('o', 'false')
        o.append('  | %s X => exact RE.of (t := 1) rfl (%s.r%d BL %s)' % (c, allE, nodes['E', k], T))
    return '\n'.join(o)


T3 = '''(app [false, true, false, true, false, true, false, true, false, true]
        (rep v [false, true, false, true] (app [false, true] (pT p (chainN xs)))))'''
BOUNCE_RE = f'''    have s1 : steps 1 ⟨cons false (lenc BL us), cons true {T3}, .E⟩ = some ⟨cons false (cons false (lenc BL us)), _, .E⟩ := rfl
    have v2 : Vis .E {T3} .C _ := v_E_01_none
    obtain ⟨t2, c2⟩ := v2 false (cons false (lenc BL us))
    have s2 : steps 1 ⟨cons false (lenc BL us), cons false {T3}, .C⟩ = some ⟨cons false (cons false (lenc BL us)), _, .A⟩ := rfl'''
BOUNCE_RA = f'''    have s1 : steps 1 ⟨cons false (lenc BL us), cons true {T3}, .E⟩ = some ⟨cons false (cons false (lenc BL us)), _, .A⟩ := rfl'''


def write():
    for M, (ns, full, re, nz) in MS.items():
        two = '''
theorem wy_two {T : Tape} (h : WT T) (m : Nat) : WY (app [false, true, false, true] (app [false, true] (pT (.two m) T))) := by
  obtain ⟨T', hT⟩ := h
  exact ⟨v_E_01_none, _, top2 hT m⟩
'''
        hqtwo = '''    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [lo] at hn; omega⟩
    obtain ⟨Z, h⟩ := wy_q (wy_two G.1 m) k
    exact ⟨Z, by rw [← rep_app_comm]; exact h⟩'''
        gtwo = '''      obtain ⟨Z, hQ⟩ := hq ho.1 G (v + 1) ho.2
      obtain ⟨k, e⟩ : ∃ k, v + 1 - lo p = k + 1 := ⟨v - lo p, by have := ho.2; simp only [NItem.ones] at this; omega⟩
      simp only [e] at hQ
      have hD := vis_out (item_a2 hQ) (zeros_front (k + 1) Z)
      exact ⟨_, nb_a2 hD %s⟩''' % ('(v_E_11_EcAdEcAd v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d v_E_00_none l_q_A_0))' if M.endswith('1LE---')
                                   else 'v_E_00_none l_q_A_0')
        sub = {'M': M, 'WYTWO': two if full else '', 'HQTWO': hqtwo if full else '    exact absurd rfl (hb m)',
               'GTWO': gtwo if full else '      exact absurd rfl ho.2.2.1', 'OKP': '' if full else ' ∧ x.a ≠ .two ∧ ∀ m, x.p ≠ .two m',
               'HB': '' if full else ' (hb : ∀ m, x.p ≠ .two m)', 'HB1o': '' if full else ' ho.2.2.2', 'HB1': '' if full else ' h.2.2.2',
               'HB2': '' if full else ' hb', 'HBF': '' if full else ' (hb : ∀ m, x.p ≠ .two m)', 'P1': '' if full else '.1',
               'DOCB': ', or in phase b = 2 with at least 2' if full else '; none has a phase 2, and the first has not b = 2',
               'N1': 'v_E_01_none ' if re else '', 'NZ1': str(nz - 1), 'NZ': str(nz), 'ZEROS': ', '.join(['false, false, false, true'] * nz),
               'A2': 'item_a2' if full else 'w_item_a2 ' + ('v_E_00_none ' if re else '') + 'v_A_00_none v_E_01_none',
               'BOUNCE': BOUNCE_RE if re else BOUNCE_RA,
               'CHAIN': 'steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 ' + ('(steps_seq trans c2 (steps_seq trans s2 c3))))' if re else 'c3))'),
               'NS': ns}
        first = M.endswith('1LE---')
        sub['WALKS'] = walks(M)
        sub['FTWO'] = gtwo.replace('\n  ', '\n')[2:].replace('⟨_, nb_a2 hD', '⟨_, nb_a2 hD').replace('l_q_A_0⟩' if not first else 'l_q_A_0))⟩',
                                   'l_q_A_0, .c _⟩' if not first else 'l_q_A_0)), .d _⟩') if full else '    exact absurd rfl ho.2.2.1'
        for name, s in (('Narrow', LEAN), ('StageZ', LEANZ)):
            for k, v in sub.items():
                s = s.replace('@' + k + '@', v)
            open(f'{R}/{M}/lean/{name}.lean', 'w').write(s)


def covered(items, full, nz, k=0):
    """Whether `stage_narrow` (Z empty, k = 0) or `stage_z` (Z = 1^k) covers the chain: items [(Q, P)] as lists of digits, lowest first, the last P is R."""
    def phase(w):       # which increment of w wraps it: 1^n, 0 1^n, 1 0 1^n
        return 1 if w and all(w) else 2 if len(w) > 1 and not w[0] and all(w[1:]) else 3 if len(w) > 1 and w[0] and not w[1] and all(w[2:]) else 0
    for i, (q, p) in enumerate(items):
        a = 2 if q == [0] else phase(q)
        b = phase(p) if p else -1
        low = b in (2, 3)
        if not a or not b or b == 3 and len(p) < 3:
            return False
        if not p and i + 1 < len(items) and not all(items[i + 1][0] or [0]):
            return False
        ones = len(q)
        if not full and (b == 2 or (i or k) and a == 2) or ones <= low:
            return False
        if i == 0 and not k and nz + low > len(q) + (a > 1):
            return False
    return True


def reaches_event(M, items, us, k=0, limit=10 ** 6):
    """Runs the change of stage from the event with Z = 1^k, these items and left units: does another event come?"""
    tr = change_walk.TR
    left = [0]
    for u in us:
        left += [1] if u == 'top' else change_walk.UNITS[u]
    right = [0] + [1, 0, 1, 0] * k
    for i, (q, p) in enumerate(items):
        right += [1, 0] * (i > 0) + [1, 1] + [c for d in q for c in stage_law.QW[d]] + [0, 1] + [c for d in p for c in stage_law.PW[d]]
    t = [0] * 400 + left[::-1] + right + [0] * 60
    p, q = 400 + len(left), 'A'
    for n in range(limit):
        if (q, t[p]) not in tr:
            return False
        t[p], d, q = tr[q, t[p]]
        p += 1 if d == 'R' else -1
        if q == 'A' and t[p - 1:p + 3] == [0, 0, 1, 1]:
            k = p + 3
            while t[k:k + 4] == [0, 0, 0, 1]:
                k += 4
            if t[k:k + 2] == [0, 1]:
                return True
    return False


def check(n):
    g = random.Random(1)
    word = {1: lambda k: [1] * k, 2: lambda k: [0] + [1] * k, 3: lambda k: [1, 0] + [1] * k}
    for M, (_, full, _, nz) in MS.items():
        change_walk.load(M)
        done = bad = 0
        while done < 2 * n:
            items = [(word[g.randint(1, 3)](g.randint(0, 4)), g.choice([[], word[g.randint(1, 3)](g.randint(1, 4))])) for _ in range(g.randint(1, 5))]
            k = g.randint(1, 5) if done >= n else 0
            if covered(items, full, nz, k):
                us = [g.choice(['d0', 'd1', 'd2', 'sep']) for _ in range(g.randint(0, 9))] + ['top']
                done += 1
                bad += not reaches_event(M, items, us, k)
        print(M, n, 'random covered chains with Z empty and', n, 'with Z = 1^k,', bad, 'without an event')


if __name__ == '__main__':
    if sys.argv[1:2] == ['check']:
        check(int(sys.argv[2]))
    else:
        write()
