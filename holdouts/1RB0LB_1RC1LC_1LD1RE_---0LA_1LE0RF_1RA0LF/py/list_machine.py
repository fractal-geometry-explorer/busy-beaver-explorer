#!/usr/bin/env python3
"""Write lean/ListMachine.lean for 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF and its sister with E0 = 1RE.

    python3 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/list_machine.py

The two machines differ in the rules of the states B, C and E on trips to the right, in one turn on the left and in two rules at
the right end; those are listed in P.  Lean checks all of them.
"""
import os

HOLDOUTS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

P = {
    "L": dict(
        text="1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF", ns="H111009",
        Ba=".r .E m L R", Bb=".r .A m L R", Ca=".r .B 0 ((m + 1) :: L) R", Cb=".r .B (m + 3) L R", d31="1 :: glue L",
        Be="(m + 1) :: L", Ee=".l .A ((m + 4) :: L) [.b, .a]",
        kA=11, kB=42, start=80,
        d3w=", o, o, z", d3good="hL.tail.glue.cons fun _ => rfl", good="(s = .C → m ≠ 1) ∧ (s = .F5 → m ≠ 2) ∧ L.head? ≠ some 2",
        W="[1, 3, 9, 1, 4, 1, 0, 1, 3, 1, 5, 3, 13, 13, 5, 1, 5, 1, 3, 1, 3, 1, 0]", W1=12, WN=351),
    "R": dict(
        text="1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF", ns="H13552",
        Ba=".r .E 0 ((m + 1) :: L) R", Bb=".r .A 0 ((m + 1) :: L) R", Ca=".r .B m L R", Cb=".r .E (m + 1) L R", d31="glue L",
        Be="1 :: (m + 1) :: L", Ee=".r .E (m + 1) L []",
        kA=5, kB=30, start=74,
        d3w="", d3good="hL.tail.glue", good="(s = .C → m ≠ 1) ∧ (s = .F5 → m ≠ 2) ∧ (s = .B → m ≠ 1) ∧ (L.head? = some 2 → s = .B ∧ m = 0)",
        W="[1, 3, 6, 6, 1, 2, 1, 3, 1, 5, 1, 3, 1, 3, 1, 14, 4, 1, 0]", W1=14, WN=199),
}

TEXT = r'''import LeftEnd
import TM.RLE
import TM.MapOrbit

/-!
# @text@: the whole machine as a machine on two lists

`LeftEnd.lean` has the rules of a trip of the head for any tape on both sides. Here they are put together, with the two ends of
the tape, into one map `next` on pairs of lists:

* on the left the lengths of the runs of 1s between single 0s, nearest first; the number `n` stands for `n + 1` ones, so
  no run is empty;
* on the right the letters `a = 01` and `b = 10`, nearest first; then blank tape.

`next_steps`: every rule of the map is a run of the machine, for all lists. `halts_iff`: **the machine halts from blank tape if and
only if the map comes to a trip to the left that has used up the whole left list and is in state D or D3.** Nothing else about
the tape is left out, so the question whether the machine halts is now a question about these two lists.

Two facts about the repeats `1001 1001 ...`, which are alternating letters on the right (a known tape on which one of the two sister
machines halts has 26 copies of `1001`):

* `threes`: in the whole run a run of three 1s is always followed by a run of 2, 5, 8, ... ones, never by another run of three. A trip to the left writes alternating letters
  for as long as it reads runs of three, so no single trip can write a long repeat.
* `repeats_grow`: this is not enough to keep the repeats short. There is a pair of lists that obeys the same law and has no two
  letters alternating at all (they are `bbbb`), and from it the map makes @W1@ alternating letters.

Written by `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/list_machine.py`; checked by the kernel.
-/

namespace @ns@

open TM TM.MR

local notation "o" => true
local notation "z" => false

/-! ## The map -/

/-- `r s m L R`: a trip to the right in state `s`, with `m` ones between the cells just behind the head and the next 0.
`l s L R`: a trip to the left in state `s`, the head on the first cell of the first run of `L`. -/
inductive Two where
  | r (s : RS) (m : Nat) (L : List Nat) (R : List Lt)
  | l (s : LS) (L : List Nat) (R : List Lt)
  deriving DecidableEq, Repr

/-- `j` letters `b` in front. -/
def bs (j : Nat) (R : List Lt) : List Lt := List.replicate j .b ++ R

/-- Three 1s in front of the first run. -/
def glue : List Nat → List Nat
  | [] => [2]
  | n :: L => (n + 3) :: L

/-- One run of a trip to the left, or the blank tape at the left end. -/
def nextL : LS → List Nat → List Lt → Option Two
  | .A, [], R => some (.r .F5 0 [] R)
  | .B, [], R => some (.r .A 3 [0] R)
  | .D, [], _ => none
  | .D3, [], _ => none
  | .A, n :: L, R => if n % 2 = 0 then some (.l .A L (.a :: bs (n / 2) R)) else some (.l .D L (bs (n / 2) R))
  | .B, 0 :: L, R => some (.l .D L (.b :: .b :: R))
  | .B, (n + 1) :: L, R =>
    if n % 2 = 0 then some (.l .A L (.a :: bs (n / 2) (.b :: .b :: .b :: R))) else some (.l .D L (bs (n / 2) (.b :: .b :: .b :: R)))
  | .D, 0 :: L, R => some (.l .B L R)
  | .D, 1 :: L, R => some (.l .A L (.b :: .a :: .a :: R))
  | .D, 2 :: L, R => some (.l .D3 L (.a :: R))
  | .D, (n + 3) :: L, R => some (.r .E 0 (1 :: n :: L) R)
  | .D3, 0 :: L, R => some (.r .B 0 (@d31@) R)
  | .D3, 1 :: L, R => some (.l .A L (.b :: .a :: .b :: .a :: R))
  | .D3, 2 :: L, R => some (.l .D3 L (.b :: .a :: R))
  | .D3, (n + 3) :: L, R => some (.r .F6 0 (1 :: n :: L) R)

/-- One letter of a trip to the right, or the blank tape at the right end. Where the trip turns, the next run is read at once. -/
def next : Two → Option Two
  | .l s L R => nextL s L R
  | .r .A m L (.a :: R) => some (.r .F6 m L R)
  | .r .A m L (.b :: R) => some (.r .F4 m L R)
  | .r .B m L (.a :: R) => some (@Ba@)
  | .r .B m L (.b :: R) => some (@Bb@)
  | .r .C m L (.a :: R) => some (@Ca@)
  | .r .C m L (.b :: R) => some (@Cb@)
  | .r .E m L (.a :: R) => some (.r .F5 (m + 3) L R)
  | .r .E m L (.b :: R) => some (.r .A (m + 2) L R)
  | .r .F4 m L (.a :: R) => nextL .D (m :: L) (.b :: R)
  | .r .F4 m L (.b :: R) => some (.r .C 0 (1 :: m :: L) R)
  | .r .F5 m L (.a :: R) => some (.r .C 0 (m :: L) R)
  | .r .F5 m L (.b :: R) => some (.r .C (m + 2) L R)
  | .r .F6 m L (.a :: R) => nextL .B (m :: L) R
  | .r .F6 m L (.b :: R) => some (.r .C 0 ((m + 3) :: L) R)
  | .r .A m L [] => some (.l .A (1 :: 1 :: m :: L) [.b, .a])
  | .r .B m L [] => some (.l .A (@Be@) [.b, .a])
  | .r .C m L [] => some (.l .A ((m + 1) :: L) [.b, .a])
  | .r .E m L [] => some (@Ee@)
  | .r .F4 m L [] => some (.l .A (1 :: m :: L) [.b, .a])
  | .r .F5 m L [] => some (.l .A (1 :: 1 :: m :: L) [.b, .a])
  | .r .F6 m L [] => some (.l .A ((m + 3) :: L) [.b, .a])

/-! ## The configurations they stand for -/

theorem pad (l : List Bool) (k : Nat) : app l blank = app (l ++ List.replicate k z) blank := by
  rw [← app_app, app_zeros_blank (List.replicate k z) (by simp)]

def lt : List Nat → Tape
  | [] => blank
  | n :: L => rep (n + 1) [o] (app [z] (lt L))

theorem lt_glue (L : List Nat) : lt (glue L) = app [o, o, o] (lt L) := by
  cases L with
  | nil => exact (pad [o, o, o] 1).symm
  | cons n L => rfl

def rt (R : List Lt) : Tape := app (cells R) blank

def Two.cfg : Two → Config
  | .r s m L R => ⟨app s.behind (rep m [o] (app [z] (lt L))), rt R, s.st⟩
  | .l s L R => at_ s (lt L) (rt R)

theorem ones (j : Nat) (X : Tape) : rep (2 * j) [o] X = rep j [o, o] X := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, rep_succ, rep_succ, ih]; rfl

theorem rt_bs (j : Nat) (R : List Lt) : rt (bs j R) = rep j [o, z] (rt R) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rep_succ, ← ih]; rfl

/-- What a rule has to do: reach the next configuration in one step or more, or stop. -/
def Does (c : Config) : Option Two → Prop
  | some t => ∃ k, steps (k + 1) c = some t.cfg
  | none => step c = none

theorem does {k : Nat} {c d : Config} {t : Two} (h : steps k c = some d) (hk : k ≠ 0) (e : d = t.cfg) : Does c (some t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact ⟨k, e ▸ h⟩

theorem does_from {k : Nat} {c c' d : Config} {t : Two} (h : steps k c' = some d) (hk : k ≠ 0) (e' : c = c') (e : d = t.cfg) :
    Does c (some t) := e' ▸ does h hk e

theorem two_mul_or (n : Nat) : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩

private theorem blankA (R : Tape) : steps @kA@ (at_ .A blank R) = some ⟨app RS.F5.behind (app [z] blank), R, .F⟩ := by
  have h := exT (a := z) (l := List.replicate 15 z) (r := LS.A.behind) (l' := [z, o, o, o, o, z] ++ List.replicate @wA@ z)
    (n := @kA@) (q := .A) (q' := .F) rfl blank R
  rw [app_zeros_blank (z :: List.replicate 15 z) (by decide), ← pad] at h
  exact h

private theorem blankB (R : Tape) : steps @kB@ (at_ .B blank R) = some ⟨app RS.A.behind (app [o, o, o, z, o, z] blank), R, .A⟩ := by
  have h := exT (a := z) (l := List.replicate 15 z) (r := LS.B.behind) (l' := [o, z, o, o, o, o, o, o, o, z, o, z] ++ List.replicate @wB@ z)
    (n := @kB@) (q := .B) (q' := .A) rfl blank R
  rw [app_zeros_blank (z :: List.replicate 15 z) (by decide), ← pad] at h
  exact h

/-- The rules of a trip to the left. -/
theorem nextL_does (s : LS) (L : List Nat) (R : List Lt) : Does (at_ s (lt L) (rt R)) (nextL s L R) := by
  match s, L with
  | .A, [] => exact does (blankA _) (by decide) rfl
  | .B, [] => exact does (blankB _) (by decide) rfl
  | .D, [] => rfl
  | .D3, [] => rfl
  | .A, n :: L =>
    obtain ⟨j, rfl | rfl⟩ := two_mul_or n
    · have e : nextL .A ((2 * j) :: L) R = some (.l .A L (.a :: bs j R)) := by
        simp only [nextL, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left j (by decide : 0 < 2)]
      rw [e]
      exact does_from (left_A_odd j (lt L) (rt R)) (by omega) (by rw [← ones]; rfl) (by rw [← rt_bs]; rfl)
    · have e : nextL .A ((2 * j + 1) :: L) R = some (.l .D L (bs j R)) := by
        simp only [nextL]; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
      rw [e]
      exact does_from (left_A_even j (lt L) (rt R)) (by omega)
        (by rw [← ones]; exact congrArg (fun X => at_ .A (app [o] X) (rt R)) (rep_app_comm (2 * j) [o] (app [z] (lt L))).symm)
        (by rw [← rt_bs]; rfl)
  | .B, 0 :: L => exact does_from (left_B_one _ _) (by decide) rfl rfl
  | .B, (n + 1) :: L =>
    obtain ⟨j, rfl | rfl⟩ := two_mul_or n
    · have e : nextL .B ((2 * j + 1) :: L) R = some (.l .A L (.a :: bs j (.b :: .b :: .b :: R))) := by
        simp only [nextL, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left j (by decide : 0 < 2)]
      rw [e]
      exact does_from (left_B_even j (lt L) (rt R)) (by omega) (by rw [← ones]; rfl)
        (by rw [show app [o, z, o, z, o, z] (rt R) = rt (.b :: .b :: .b :: R) from rfl, ← rt_bs]; rfl)
    · have e : nextL .B ((2 * j + 1 + 1) :: L) R = some (.l .D L (bs j (.b :: .b :: .b :: R))) := by
        simp only [nextL]; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
      rw [e]
      exact does_from (left_B_odd j (lt L) (rt R)) (by omega)
        (by rw [← ones]; exact congrArg (fun X => at_ .B (app [o, o] X) (rt R)) (rep_app_comm (2 * j) [o] (app [z] (lt L))).symm)
        (by rw [show app [o, z, o, z, o, z] (rt R) = rt (.b :: .b :: .b :: R) from rfl, ← rt_bs]; rfl)
  | .D, 0 :: L => exact does_from (left_D_one _ _) (by decide) rfl rfl
  | .D, 1 :: L => exact does_from (left_D_two _ _) (by decide) rfl rfl
  | .D, 2 :: L => exact does_from (left_D_three _ _) (by decide) rfl rfl
  | .D, (n + 3) :: L => exact does_from (left_D_four (rep n [o] (app [z] (lt L))) _) (by decide) rfl rfl
  | .D3, 0 :: L => exact does_from (left_D3_one _ _) (by decide) rfl (by show _ = (⟨app RS.B.behind (app [z@d3w@] (lt (glue L))), rt R, .B⟩ : Config); rw [lt_glue]; rfl)
  | .D3, 1 :: L => exact does_from (left_D3_two _ _) (by decide) rfl rfl
  | .D3, 2 :: L => exact does_from (left_D3_three _ _) (by decide) rfl rfl
  | .D3, (n + 3) :: L => exact does_from (left_D3_four (rep n [o] (app [z] (lt L))) _) (by decide) rfl rfl

theorem steps_one (c : Config) : steps 1 c = step c := by
  cases e : step c with
  | none => simp [TM.steps, e]
  | some d => exact steps_succ_of_step trans 0 e

/-- A turn joins the trip to the left one step in. -/
theorem does_turn {a : Nat} {c c' : Config} (h : steps a c = steps 1 c') (ha : a ≠ 0) (hc : ∃ d, steps a c = some d) :
    ∀ {t : Option Two}, Does c' t → Does c t
  | none, h' => by
    obtain ⟨d, hd⟩ := hc
    rw [hd, steps_one, show step c' = none from h'] at h; cases h
  | some t, ⟨k, hk⟩ => by
    obtain ⟨d, hd⟩ := hc
    have h₁ : step c' = some d := by rw [← steps_one, ← h, hd]
    have h₂ : steps k d = some t.cfg := by rw [← hk]; exact (steps_succ_of_step trans k h₁).symm
    exact does (seq hd h₂) (by omega) rfl

/-- At the right end a trip turns within a few blank cells. -/
theorem end_ {k : Nat} {s : RS} {w r : List Bool} (h : bsteps trans k (s.behind, List.replicate 16 z, s.st) = some (w, r, .A)) (X : Tape) :
    steps k ⟨app s.behind X, rt [], s.st⟩ = some ⟨app w X, app r blank, .A⟩ := by
  have h := bsteps_spec trans k h X blank
  rw [show app (List.replicate 16 z) blank = blank from app_zeros_blank _ rfl] at h
  exact h

private theorem endR {r : List Bool} (h : r.all (· == false) = true) :
    app (o :: (LS.A.behind ++ (cells [.b, .a] ++ r))) blank = cons o (app LS.A.behind (rt [.b, .a])) := by
  rw [app_cons, ← app_app, ← app_app, app_zeros_blank r h]; rfl

/-- **Every rule of the map is a run of the machine**, for all lists; where the map stops, the machine halts. -/
theorem next_steps (t : Two) : Does t.cfg (next t) := by
  match t with
  | .l s L R => exact nextL_does s L R
@right@
  | .r .F4 m L (.a :: R) => exact does_turn (turn_F4 _ _) (by decide) ⟨_, exR_L rfl _ _⟩ (nextL_does .D (m :: L) (.b :: R))
  | .r .F6 m L (.a :: R) => exact does_turn (turn_F6 _ _) (by decide) ⟨_, exR_L rfl _ _⟩ (nextL_does .B (m :: L) R)
@ends@

/-! ## The run from blank tape -/

/-- The lists after @start@ steps from blank tape. -/
def start : Two := .l .A [1, 1, 0] [.b, .a]

theorem start_reached : steps @start@ init = some start.cfg := by
@startproof@

theorem nextL_none {s : LS} {L : List Nat} {R : List Lt} (h : nextL s L R = none) : (s = .D ∨ s = .D3) ∧ L = [] := by
  unfold nextL at h
  split at h <;> first | exact ⟨.inl rfl, rfl⟩ | exact ⟨.inr rfl, rfl⟩ | cases h | (split at h <;> cases h)

theorem next_none {t : Two} (h : next t = none) : ∃ s R, t = .l s [] R ∧ (s = .D ∨ s = .D3) := by
  unfold next at h
  split at h <;> first
    | cases h
    | exact absurd (nextL_none h).2 (by simp)
    | (obtain ⟨h₁, rfl⟩ := nextL_none h; exact ⟨_, _, rfl, h₁⟩)

/-- **The machine halts from blank tape if and only if the map comes to a trip to the left that has used up the whole left list
and is in state D or D3.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n s R, orbit next start n = some (.l s [] R) ∧ (s = .D ∨ s = .D3) := by
  rw [HaltsFromBlank, halts_iff_orbit (next := next) (Rel := fun t c => c = t.cfg) (s₀ := start) ⟨_, _, start_reached, rfl⟩]
  · constructor
    · rintro ⟨n, hn⟩
      induction n with
      | zero => cases hn
      | succ n ih =>
        cases e : orbit next start n with
        | none => exact ih e
        | some t =>
          simp only [orbit, e, Option.bind] at hn
          obtain ⟨s, R, rfl, hs⟩ := next_none hn
          exact ⟨n, s, R, e, hs⟩
    · rintro ⟨n, s, R, h, hs⟩
      refine ⟨n + 1, ?_⟩
      rcases hs with rfl | rfl <;> (simp only [orbit, h]; rfl)
  · rintro t c rfl
    have h := next_steps t
    cases e : next t with
    | none => rw [e] at h; exact ⟨0, _, rfl, h⟩
    | some t' => rw [e] at h; obtain ⟨k, hk⟩ := h; exact ⟨_, ⟨k, hk⟩, rfl⟩

/-! ## The repeats `1001 1001 ...` -/

/-- Every run of three 1s is followed on its right by a run of 2, 5, 8, ... ones (the list holds the lengths less one). -/
def Threes : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: L => (y = 2 → x % 3 = 1) ∧ Threes (y :: L)

/-- What every rule keeps. -/
def Good : Two → Prop
  | .l _ L _ => Threes L
  | .r s m L _ => Threes L ∧ @good@

theorem Threes.cons {x : Nat} {L : List Nat} (h : Threes L) (hx : L.head? = some 2 → x % 3 = 1) : Threes (x :: L) := by
  cases L with
  | nil => trivial
  | cons y L => exact ⟨fun e => hx (by rw [e]; rfl), h⟩

theorem Threes.tail {x : Nat} {L : List Nat} (h : Threes (x :: L)) : Threes L := by
  cases L with
  | nil => trivial
  | cons y L => exact h.2

theorem Threes.head {x : Nat} {L : List Nat} (h : Threes (x :: L)) : L.head? = some 2 → x % 3 = 1 := by
  cases L with
  | nil => intro e; cases e
  | cons y L => intro e; cases e; exact h.1 rfl

theorem Threes.glue {L : List Nat} (h : Threes L) : Threes (glue L) := by
  cases L with
  | nil => trivial
  | cons n L => exact h.tail.cons fun e => by have := h.head e; omega

theorem glue_head (L : List Nat) (h : (glue L).head? = some 2) : L = [] := by
  cases L with
  | nil => rfl
  | cons n L => simp [@ns@.glue] at h

theorem nextL_good {s : LS} {L : List Nat} {R : List Lt} {t : Two} (hL : Threes L) (h : nextL s L R = some t) : Good t := by
  unfold nextL at h
  split at h <;> try split at h
  all_goals first
    | (cases h; done)
    | (cases h; first
        | exact hL.tail
        | exact ⟨trivial, by simp⟩
        | exact ⟨@d3good@, by simp⟩
        | exact ⟨(hL.tail.cons fun e => by have := hL.head e; omega).cons fun _ => rfl, by simp⟩)

theorem next_good {t t' : Two} (ht : Good t) (h : next t = some t') : Good t' := by
  unfold next at h
  split at h
@goodcases@

/-- **In the whole run, every run of three 1s is followed by a run of 2, 5, 8, ... ones**, so two runs of three are never
neighbours. -/
theorem threes (n : Nat) {t : Two} (h : orbit next start n = some t) : Good t := by
  induction n generalizing t with
  | zero => cases h; exact ⟨by simp, by simp, trivial⟩
  | succ n ih =>
    simp only [orbit] at h
    cases e : orbit next start n with
    | none => rw [e] at h; cases h
    | some t₁ => rw [e] at h; exact next_good (ih e) h

/-- The longest stretch of alternating letters: so far, the stretch that ends here, the last letter. -/
def alt : Nat → Nat → Lt → List Lt → Nat
  | best, _, _, [] => best
  | best, cur, x, y :: R => let c := if x = y then 1 else cur + 1; alt (max best c) c y R

def longest : List Lt → Nat
  | [] => 0
  | x :: R => alt 1 1 x R

def Two.letters : Two → List Lt
  | .r _ _ _ R => R
  | .l _ _ R => R

/-- Two lists that obey the law of `threes`, with no two letters alternating. -/
def seed : Two := .l .D @W@ [.b, .b, .b, .b]

/-- **The rules and the law of `threes` do not keep the repeats short**: from `seed` the map makes @W1@ alternating letters. -/
theorem repeats_grow : Good seed ∧ longest seed.letters = 1 ∧
    ∃ t, orbit next seed @WN@ = some t ∧ longest t.letters = @W1@ := by
  refine ⟨by simp [Good, seed, Threes], rfl, ?_⟩
  have h : ((orbit next seed @WN@).map fun t => longest t.letters) = some @W1@ := by decide +kernel
  cases e : orbit next seed @WN@ with
  | none => rw [e] at h; cases h
  | some t => rw [e] at h; exact ⟨t, rfl, by simpa using h⟩

end @ns@
'''

BEHIND = {"A": "101111", "B": "1111", "C": "11111", "E": "111111", "F4": "01101101", "F5": "01111", "F6": "01101111"}
END_STEPS = {"A": 60, "B": 25, "C": 24, "E": 30, "F4": 13, "F5": 61, "F6": 13}
LEFT = {"A": "0101", "B": "001011010"}


def window(text, left, right, q, stop):
    """Steps inside a window (left nearest first) until `stop(steps, left, right)`: steps, left, right."""
    left, right, n = list(left), list(right), 0
    rows = text.split("_")
    while not stop(n, left, right):
        w = rows["ABCDEF".index(q)][3 * int(right[0]):][:3]
        n, right[0], q = n + 1, w[0], w[2]
        if w[1] == "R":
            left.insert(0, right.pop(0))
        else:
            right.insert(0, left.pop(0))
    return n, "".join(left), "".join(right)


def cells(s):
    return "[" + ", ".join("o" if c == "1" else "z" for c in s) + "]"


def split(s):
    """A word of cells without the 0s at its end, and how many there are."""
    t = s.rstrip("0")
    return t, len(s) - len(t)


def gen(tt):
    p = dict(P[tt])
    behind = dict(BEHIND, **({"B": "1111011"} if tt == "R" else {}))
    right = []
    for s in "A B C E F4 F5 F6".split():
        for x in "ab":
            if (s, x) not in (("F4", "a"), ("F6", "a")):
                right.append(f"  | .r .{s} m L (.{x} :: R) => exact does_from (right_letter (s := .{s}) (x := .{x}) rfl _ _) (by decide) rfl rfl")
    ends = []
    for s, u in behind.items():
        if s == "E" and tt == "R":
            ends.append("  | .r .E m L [] => exact ⟨0, rfl⟩")
            continue
        k, w, r = window(p["text"], u, "0" * 16, s[0], lambda n, *_: n == END_STEPS[s])
        assert r.startswith("101011001") and set(r[9:]) <= {"0"}, (s, r)
        ends.append(f"  | .r .{s} m L [] =>\n    exact does (end_ (s := .{s}) (k := {k}) (w := {cells(w)}) (r := {cells(r)}) rfl _) (by decide)\n"
                    f"      (congrArg (fun r => (⟨_, r, .A⟩ : Config)) (endR (r := List.replicate {len(r) - 9} z) rfl))")
    p["right"], p["ends"] = "\n".join(right), "\n".join(ends)
    for s in "AB":
        n, left, _ = window(p["text"], "0" * 15, "0" + LEFT[s], s, lambda n, l, r: not r)
        assert n == p["k" + s], (s, n)
        known = 6 if s == "A" else 12
        assert set(left[known:]) <= {"0"}
        p["w" + s] = len(left) - known
    n, left, right_ = window(p["text"], "0" * 20, "0" * 20, "A", lambda n, *_: n == p["start"])
    (lw, lz), (rw, rz) = split(left), split(right_)
    lw, lz = lw + "0", lz - 1
    p["startproof"] = (f"  have h := bsteps_spec trans {n} (l := List.replicate 20 z) (r := List.replicate 20 z) (q := .A)\n"
                       f"    (l' := {cells(lw)} ++ List.replicate {lz} z) (r' := {cells(rw)} ++ List.replicate {rz} z) (q' := .A) rfl blank blank\n"
                       "  rw [← pad, ← pad, show app (List.replicate 20 z) blank = blank from app_zeros_blank _ rfl] at h\n"
                       "  exact h")
    p["goodcases"] = GOOD
    t = TEXT
    for _ in range(3):
        for k, v in p.items():
            t = t.replace(f"@{k}@", str(v))
    assert "@" not in t.replace("@[", ""), t[t.index("@") - 60:t.index("@") + 60]
    return t


GOOD = r'''  · exact nextL_good ht h
  all_goals
    obtain ⟨h₁, h₂⟩ := ht
    simp at h₂
    first
      | (cases h; done)
      | (injection h with h; subst h
         simp only [Good]
         first | refine ⟨?_, ?_⟩ | skip
         all_goals first
           | exact h₁
           | (repeat (first | exact h₁ | refine Threes.cons ?_ ?_)
              all_goals first
                | (simp [h₂]; done)
                | (simp; omega)
                | (intro e; have := h₂.2 e; omega))
           | (simp [h₂]; done)
           | (simp [h₂]; omega)
           | (simp; omega))
      | (refine nextL_good (h₁.cons ?_) h; simp [h₂])'''


if __name__ == "__main__":
    for tt in "LR":
        path = os.path.join(HOLDOUTS, P[tt]["text"], "lean", "ListMachine.lean")
        with open(path, "w") as f:
            f.write(gen(tt))
        print(path)
