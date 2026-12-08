import EpochRun

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: the counter lemma, stated

A pure counter is a word of the tokens `D = 1100` (doubler), `o = 0110` (digit 0) and `i = 0010` (digit 1), then
blank tape. The excess of a word is its number of digits minus its number of doublers.

From epoch 12 on, the real counter has the shape `P f I`:
- `P` is a fixed 40-token prefix;
- every prefix of `P f` has excess at most 1, and `P f` has excess 0 (a fraction part);
- `I` is one of two 17-digit words, `iooiiiiiiiiiioiii` or `oooiiiiiiiiiioiii` (the integer part);
- `S(P f) <= 9`, where `S` sums `2^e` over the tokens (`e` the excess before the token). Without this bound a long
  fraction part such as `o^8 (oD)^k` makes the widget's walk take longer than an epoch.

`InvStar` says this. `not_halts_of_counter_lemma`: if `Epoch` keeps `InvStar`, the machine never halts.
`CounterLemma` itself is open. The weaker property "excess 17, proper prefixes at most 16" is not kept: for
`P o^19 i^5 D o o`, the junction left by the epoch's `110` visit needs 262,154 visits to flush, more than 253,952.
-/

namespace H130321

open TM

inductive Tok where
  | D | o | i
  deriving DecidableEq, Repr

def Tok.bits : Tok → List Bool
  | .D => [true, true, false, false]
  | .o => [false, true, true, false]
  | .i => [false, false, true, false]

def Tok.weight : Tok → Int
  | .D => -1
  | _ => 1

def enc : List Tok → List Bool
  | [] => []
  | t :: w => t.bits ++ enc w

/-- Every prefix (the empty one and the whole word included) has excess at most 1, and the whole word has excess 0
(`e` is the excess so far). -/
def fracOK (e : Int) : List Tok → Bool
  | [] => e == 0
  | t :: w => decide (e ≤ 1) && fracOK (e + t.weight) w

/-- The fixed prefix of the counter. -/
def Pre : List Tok := [.o, .D, .D, .o, .D, .D, .D, .D, .D, .o, .D, .D, .o, .o, .D, .D, .o, .D, .o, .o, .D, .o, .D, .o, .D, .D, .D, .o, .D, .D, .o, .D, .o, .o, .o, .D, .D, .D, .D, .o]

/-- The two integer parts. -/
def I1 : List Tok := [.i, .o, .o, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .o, .i, .i, .i]
def I0 : List Tok := [.o, .o, .o, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .o, .i, .i, .i]

/-- `S(w)`, the sum over the tokens of `w` of `2^e` with `e` the excess before the token, as `num / 2^k`. A carry
reaches a token of excess `e` about once per `2^e` visits at the head, so `S` bounds how long a widget needs to
cross `w`. -/
def sDy : List Tok → Nat × Nat
  | [] => (0, 0)
  | .D :: w => ((sDy w).1 + 2 ^ ((sDy w).2 + 1), (sDy w).2 + 1)
  | _ :: w => (2 * (sDy w).1 + 2 ^ (sDy w).2, (sDy w).2)

/-- `S(w) ≤ c`. -/
def sOK (c : Nat) (w : List Tok) : Bool := decide ((sDy w).1 ≤ c * 2 ^ (sDy w).2)

/-- The bound on `S(Pre f)`: 8.262 at epoch 12 and 8.245 from epoch 14 on in the real run. -/
def SBound : Nat := 9

def InvStar (B : Tape) : Prop :=
  ∃ f : List Tok, fracOK 0 (Pre ++ f) = true ∧ sOK SBound (Pre ++ f) = true ∧
    (B = app (enc (Pre ++ f ++ I1)) blank ∨ B = app (enc (Pre ++ f ++ I0)) blank)

/-- The fraction part after `Pre` at top visit 48 (epoch 12). -/
def f12 : List Tok := [.D, .o, .D, .D, .o, .D, .o, .D, .D, .D, .D, .D, .o, .D, .D, .o, .D, .o, .i, .i, .D, .o, .i, .o, .i, .i, .i, .D, .D, .o, .i, .i, .i, .i, .i, .i, .i, .i]

theorem inv_B12 : InvStar (app B12 blank) := by
  refine ⟨f12, by decide +kernel, by decide +kernel, Or.inr ?_⟩
  have : enc (Pre ++ f12 ++ I0) = B12 ++ [false] := by decide +kernel
  rw [this, ← app_app]
  simp only [app_cons, app_nil, cons_false_blank]

/-- The counter lemma: from every counter with `InvStar`, the visits of one epoch exist and give a counter with
`InvStar`. Open. -/
def CounterLemma : Prop := ∀ B, InvStar B → ∃ B', Epoch B B' ∧ InvStar B'

theorem not_halts_of_counter_lemma (h : CounterLemma) : ¬ HaltsFromBlank :=
  not_halts_of_inv InvStar 11 _ base12 inv_B12 h


/-- The counter lemma with room for transients: from every counter with `InvStar`, some positive number of epochs
exists and returns to `InvStar`. (One epoch is not always enough: for `f = D^20 o^28` the integer part briefly
holds a doubler and is back after the next epoch.) Open. -/
def CounterLemmaK : Prop := ∀ B, InvStar B → ∃ n B', 0 < n ∧ EpochN n B B' ∧ InvStar B'

theorem not_halts_of_counter_lemmaK (h : CounterLemmaK) : ¬ HaltsFromBlank :=
  not_halts_of_inv' InvStar 11 _ base12 inv_B12 h


/-! ## The two-epoch candidate `InvC`

The window-avoidance analysis found that no one-epoch property tried so far is closed: unusual counters leave the
real shape for an epoch or two and come back. The candidate that survives all tests (adversarial hill climbs
included) is checked over two epochs. The counter is pure, starts with `Pre`, has total excess 17 with every prefix
at most 17, and `S` of all tokens but the last 17 is at most `C`; the top 17 tokens are otherwise arbitrary. -/

def excessT : List Tok → Int
  | [] => 0
  | t :: w => t.weight + excessT w

/-- Every prefix (the empty one and the whole word included) has excess at most `k` (`e` is the excess so far). -/
def maxOK (k e : Int) : List Tok → Bool
  | [] => decide (e ≤ k)
  | t :: w => decide (e ≤ k) && maxOK k (e + t.weight) w

/-- The bound on every prefix's excess is needed: without it, a doubler in the top lets the excess reach 18 inside
the top, and the widget then needs 794,890 visits for `Pre ++ aaaaaaaaaaaaaDaaDD ++ aaaaaaabDabbbbbbD`. -/
def invC (C : Nat) (w : List Tok) : Bool :=
  Pre.isPrefixOf w && excessT w == 17 && sOK C (w.take (w.length - 17)) && maxOK 17 0 w

def InvC (C : Nat) (B : Tape) : Prop := ∃ w : List Tok, invC C w = true ∧ B = app (enc w) blank

theorem inv_B12C : InvC 2000 (app B12 blank) := by
  refine ⟨Pre ++ f12 ++ I0, by decide +kernel, ?_⟩
  have : enc (Pre ++ f12 ++ I0) = B12 ++ [false] := by decide +kernel
  rw [this, ← app_app]
  simp only [app_cons, app_nil, cons_false_blank]

/-- `InvC 2000` comes back after two epochs: **false** (8 December 2026). `Counterex.lean`: `wbad = Pre o^10 o^9 i^6 D o`
satisfies `invC 2000`, and the computed epoch leaves an impure counter (`epoch_wbad`, `not_invC_B1`); simulation
shows it still impure after the second and third epochs. Kept as a statement for reference. -/
def CounterLemma2 : Prop := ∀ B, InvC 2000 B → ∃ B', EpochN 2 B B' ∧ InvC 2000 B'

theorem not_halts_of_counter_lemma2 (h : CounterLemma2) : ¬ HaltsFromBlank :=
  not_halts_of_inv' (InvC 2000) 11 _ base12 inv_B12C
    (fun B hB => by obtain ⟨B', h1, h2⟩ := h B hB; exact ⟨2, B', by decide, h1, h2⟩)

end H130321
