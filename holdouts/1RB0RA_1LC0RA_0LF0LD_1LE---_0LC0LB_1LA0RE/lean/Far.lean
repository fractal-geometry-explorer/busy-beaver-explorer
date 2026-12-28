import Signal
import TM.Cascade

/-!
# No halt for a very long time

The growing side of the tape only sends the head back in the states B, D, B, D, ... (`Signal.lean`), so the irregular side can be followed
alone. `TM/Cascade.lean` does that for `2^e` rounds at once, and `TM.Cascade.rounds` turns them into steps of the machine.
-/

namespace H142609.Far

open TM TM.Signal TM.Cascade H142609.Signal

/-- The growing side with its number of steps: from `side 0 n` the head comes back in B, then in D, and the side is `side 0 (n + 1)`. -/
theorem sends (n : Nat) : ∃ Y m1 m2, 16 * n ≤ m1 + m2 ∧ LeavesIn trans .R m1 ⟨side 0 n, [], .A⟩ .B Y ∧
    LeavesIn trans .R m2 ⟨Y, [], .A⟩ .D (side 0 (n + 1)) := by
  refine ⟨side 2 n, 8 * n, 8 * n, by omega, ?_, ?_⟩
  · have h0 := cross_away_in (δ := trans) (a := .R) (k := 4) (u := [false, true, false, true, false, true, false, true, false, true]) (w := [false, true, false, true]) (v := [false, true, false, true]) (s := .A)
      (fun _ _ => rfl) n (app [] blank) []
    have h1 : hrun trans .R 22 ⟨app [false, true, false, true, false, true, false, true, false, true] blank, [] ++ repL n [false, true, false, true] [], .A⟩ = some ⟨app [true, true, false, true, false, true, false, true, false, true, false, true] blank, [] ++ repL n [false, true, false, true] [], .E⟩ := rfl
    have h2 := cross_back_in (δ := trans) (a := .R) (k := 4) (u := [true]) (w := [true, false, true, false]) (v := [false, true, false, true]) (s := .E)
      (fun _ _ => rfl) n (app [true, false, true, false, true, false, true, false, true, false, true] blank) []
    have hX := (move n [false] [true, false, true, false] [true, false, true, false, true, false, true]).trans
      (move n [false, true, false, true, false] [true, false, true, false] [true, false, true])
    refine ⟨_, _, by omega, hrun_seq (hrun_seq h0 h1) h2, ?_⟩
    exact congrArg (Out.ex St.B) hX
  · have h0 := cross_away_in (δ := trans) (a := .R) (k := 4) (u := [false, true, false, true, false, true, false, true, false]) (w := [true, false, true, false]) (v := [false, true, false, true]) (s := .A)
      (fun _ _ => rfl) n (app [true, false, true] blank) []
    have h1 : hrun trans .R 26 ⟨app [false, true, false, true, false, true, false, true, false, true, false, true] blank, [] ++ repL n [false, true, false, true] [], .A⟩ = some ⟨app [true, true, false, true, false, true, false, true, false, true, false, true, false, true] blank, [] ++ repL n [false, true, false, true] [], .C⟩ := rfl
    have h2 := cross_back_in (δ := trans) (a := .R) (k := 4) (u := [true]) (w := [true, false, true, false]) (v := [false, true, false, true]) (s := .C)
      (fun _ _ => rfl) n (app [true, false, true, false, true, false, true, false, true, false, true, false, true] blank) []
    have hX := (((move n [false] [true, false, true, false] [true, false, true, false, true, false, true, false, true]).trans
      (move n [false, true, false, true, false] [true, false, true, false] [true, false, true, false, true])).trans
      (move n [false, true, false, true, false, true, false, true, false] [true, false, true, false] [true])).trans (again n)
    refine ⟨_, _, by omega, hrun_seq (hrun_seq h0 h1) h2, ?_⟩
    exact congrArg (Out.ex St.D) hX

/-- How the irregular side answers: always in state A. -/
def ans : Tab St := fun q => if q = .D ∨ q = .B then some .A else none

def code : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def opts : Opts St := ⟨code, 20000, 12, 2⟩

/-- One round: the head comes in D and then in B. -/
def round : W St := .node 999 (.leaf 3 .D) (.leaf 1 .B)

/-- The irregular side at step 333. -/
def left : List Bool := false :: there.map Prod.fst

def begin : Chain trans .L ans := .cons left.length (enc left) (fun _ => none) 0 ∅ .nil

/-- `2^e` rounds of the irregular side. -/
def far (e : Nat) : Bool := (exec opts (dbl round e) begin ⟨∅, 1000000, 0, 1⟩).2.isSome

/-- `2^e` rounds without a halt are at least `8 * (2^e * (2^e - 1))` steps without a halt. -/
theorem far_ok {e N : Nat} (h : far e = true) (hN : N ≤ 16 * (2 ^ e * (2 ^ e - 1) / 2)) :
    ∃ c, TM.steps trans N (blankCfg .A) = some c := by
  unfold far at h
  obtain ⟨⟨c, hc⟩, _⟩ := Option.isSome_iff_exists.mp h
  rw [dbl_toList] at hc
  obtain ⟨k, hk, hs⟩ := rounds (δ := trans) (a := .L) (f := ans) (x := .A) (y := .A) (V := side 0) (p := .D) (q := .B) rfl rfl sends (2 ^ e) _ _ hc
  obtain ⟨f, hf, ht⟩ := at_opening
  have h0 : trun trans 0 333 (start .A) = some f.tr := by
    have := frun_tr trans 0 333 ⟨[], [], .A, 0, []⟩
    rw [hf] at this
    exact this
  have h1 := trun_steps trans 0 333 (start .A)
  rw [h0, ht] at h1
  have h2 : begin.tape = app [false] (app (there.map Prod.fst) blank) := by
    show app (bits left.length (enc left)) blank = _
    rw [bits_enc]; rfl
  rw [h2] at hs
  have h3 := steps_seq trans h1 hs
  obtain ⟨M, hM⟩ : ∃ M, 333 + k = N + M := ⟨333 + k - N, by omega⟩
  rw [hM] at h3
  exact steps_le trans h3

end H142609.Far
