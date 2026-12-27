import AnyGap
import GapCopies

/-!
# The places of the real run where a stock is made: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the strings are read off the real run, and the lists for the two tapes with k copies are read off runs with k copies.  Lean checks everything.

* `plan2_ok` to `planN5_ok`: the plans (AnyGap.lean) of five strings that stand left of a gap in the real run: three make a stock, two never do, and the packets and words are counted.
* `place5`: a string with k copies of a word in front, for every k.
* `ones_gap`: a string with 14 k + 13 ones, for every k.  In a loop of 6 packets 14 ones become the inert string `a 1^6 a u a 1^8 u^2`.  When the ones are used up, the
  block behind them becomes a stock.
* `first_open`: at the first gap after the collapse more packets would be needed than fit into the gap, so no stock is made there.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## The strings and lists of carries -/

/-- A marker. -/
def mc10 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]⟩
/-- A marker. -/
def mc11 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true], [false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true]⟩
/-- A marker. -/
def mc12 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true]⟩
/-- An inert string. -/
def iq0 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def iq1 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true]
/-- An inert string. -/
def iq2 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true]
/-- An inert string. -/
def iq3 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def iq4 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true]
/-- An inert string. -/
def iq5 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def iq6 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def iq7 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def iq8 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def iq9 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def iq10 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def iq11 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true]
/-- An inert string. -/
def iq12 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true]

/-- What stands left of the gap of 3.3 * 10^33 cells: 14 k + 13 ones between two strings. -/
def strOnes : List Seg := [.lit [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false], .cop [true, true, true, true, true, true, true, true, true, true, true,
    true, true, true] 0, .lit [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false,
    true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true]]

/-- The tape in the loop. -/
def inOnes : List Seg := [.lit [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false], .cop [true, false, true, false, true, false, true, false, true, false, true, false, true, false] 0,
    .lit [true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true]]

/-- 17 carries from the first checkpoint to the loop. -/
def preOnes : List COp := [g0, g0, g0, .go [.run, .zipL 0, .ent, .run, .zipR 0, .reL .nil, .run], g0, g0, g0, g0, .ink 2 iq0,
    g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 1 iq1, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 2 iq2]

/-- A turn of the loop: 6 carries, 14 ones. -/
def loopOnes : List COp := [g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 2 iq3]

/-- What stands left of the first gap after the collapse: k = 105 copies of a word of 38 cells. -/
def strG1 : List Seg := [.lit [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true], .cop [true, false, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, false] 0, .lit [true, false, true, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]]

/-- The tape in the loop. -/
def inG1 : List Seg := [.lit [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, true, true, true], .cop [true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, true, true, true] 0, .lit [true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]]

/-- 161 carries from the first checkpoint to the loop. -/
def preG1 : List COp := [g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 2 iq4, g0, g0, g0, g0, g0, g0, g0,
    g0, .lev 5 mc10, g0, .go [.run, .zipL 8, .ent, .run, .zipR 14, .run, .zipL 0, .ent, .run, .reR .un, .run, .zipR 26,
    .run], .re (.rollB), g0, g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, g0, g0, g0, .lev 4 mkA, g0, g0, g0, g0, g0,
    .go [.run, .zipL 8, .ent, .run, .zipR 6, .run, .reL .un, .ent, .run, .reL .un, .ent, .run], .ink 2 iq1, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, .ink 2 iq6, g0, g0, g0, g0, g0, g0, .lev 4 mkA, g0, g0, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0,
    g0, g0, .lev 5 mkA, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 2 iq2, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .lev 15 mc11, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, .ink 2 iq8, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 6 mkA, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, .go [.run, .reL .un, .ent, .run], .lev 6 mkA, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un,
    .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 19 mc0]

/-- A turn of the loop: 131 carries, 8 copies. -/
def loopG1 : List COp := [g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0,
    g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 23 mc12, g0, g0, g0, g0, g0, g0, g0, .ink 2 iq1, g0, g0, g0, g0, g0,
    g0, .ink 2 iq1, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run],
    .ink 1 iq9, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0, g0, .ink 1 iq10, g0, g0, g0, g0, g0, g0, g0, .ink 2 iq1, g0, g0,
    g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, g0, .lev 3 mkA, g0, .go [.run, .reL .un, .ent, .run], .ink 1 iq11, g0,
    g0, .go [.run, .reL .un, .ent, .run], .ink 2 iq1, g0, g0, g0, g0, g0, g0, g0, .ink 1 iq6, g0, g0, .lev 2 mkA, g0,
    .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0,
    g0, g0, g0, g0, g0, .ink 1 iq12]

/-- The string left of the gap of 1.9 * 10^23 cells. -/
def strG2 : List Bool := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true]

/-- The string left of the gap of 8.1 * 10^29 cells. -/
def strG4 : List Bool := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true]

/-- The string left of a gap of 7.8 * 10^23 cells. -/
def strN3 : List Bool := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true]

/-- The string left of a gap of 2.1 * 10^32 cells. -/
def strN5 : List Bool := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true]

/-- 262 carries from the tape with 42 copies, all as plain cells. -/
def moreG1 : List COp := [g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 23 mc12, g0, g0, g0, g0, g0, g0, g0,
    .ink 2 iq1, g0, g0, g0, g0, g0, g0, .ink 2 iq1, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    .ink 1 iq9, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0, g0, .ink 1 iq10, g0, g0, g0, g0, g0, g0, g0, .ink 2 iq1, g0, g0,
    g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, g0, .lev 3 mkA, g0, g0, .ink 1 iq11, g0, g0, g0, .ink 2 iq1, g0, g0, g0,
    g0, g0, g0, g0, .ink 1 iq6, g0, g0, .lev 2 mkA, g0, g0, g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, .ink 1 iq12, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 23 mc12, g0, g0, g0, g0, g0, g0, g0,
    .ink 2 iq1, g0, g0, g0, g0, g0, g0, .ink 2 iq1, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    .ink 1 iq9, g0, g0, .ink 1 iq7, g0, g0, g0, g0, g0, g0, g0, .ink 1 iq10, g0, g0, g0, g0, g0, g0, g0, .ink 2 iq1, g0, g0,
    g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, g0, .lev 3 mkA, g0, g0, .ink 1 iq11, g0, g0, g0, .ink 2 iq1, g0, g0, g0,
    g0, g0, g0, g0, .ink 1 iq6, g0, g0, .lev 2 mkA, g0, g0, g0, g0, g0, g0, g0, g0, .ink 2 iq5, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, .ink 1 iq12]

/-! ## Plans, computed by `planOf` and written down so that the kernel only has to check them -/

/-- An inert string. -/
def ip13 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true]
/-- An inert string. -/
def ip14 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def ip15 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def ip16 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true]
/-- A marker. -/
def mp0 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], [false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]⟩
/-- An inert string. -/
def ip17 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def ip18 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def ip19 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true]
/-- A marker. -/
def mp1 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true], [false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    [true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true]⟩
/-- An inert string. -/
def ip20 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true]
/-- An inert string. -/
def ip21 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
/-- An inert string. -/
def ip22 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def ip23 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true]
/-- An inert string. -/
def ip24 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true]
/-- A marker. -/
def mp2 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], [false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]⟩
/-- A marker. -/
def mp3 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]⟩
/-- An inert string. -/
def ip25 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- A marker. -/
def mp4 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true]⟩
/-- An inert string. -/
def ip26 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true]
/-- A carry that takes nothing. -/
def q0 : Op := .go [] 0

/-- What `planOf 3000 strG2` returns. -/
def plan2 : Plan := ⟨[q0, q0, q0, q0, q0, q0, .ink 2 ip13, q0, q0, q0, q0, .ink 1 iq7, q0, q0, q0, q0, q0, q0, .ink 1 iq6,
    q0, q0, q0, .ink 1 iq7, q0, q0, q0, q0, q0, q0, .ink 2 iq1, q0, q0, q0, q0, q0, q0, q0, .ink 2 ip14, q0, q0, q0, q0, q0,
    .ink 2 iq2, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .lev 9 mc1, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, .ink 1 ip15, q0, q0, q0, .ink 1 iq7, q0, q0, q0, q0, q0, q0, q0, .ink 2 iq1, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, .ink 2 ip16, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    .lev 13 mc11, q0, q0, q0, q0, .lev 3 mkA, q0, q0, .lev 2 mkA, q0, q0, q0, q0, q0, .ink 1 iq6, q0, q0, .ink 1 iq7, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, .ink 2 iq10, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .lev 17 mp0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    .ink 2 ip17, q0, q0, q0, q0, .go [1] 0, q0, q0, q0, .ink 1 ip18, q0, q0, q0, q0, q0, .ink 2 iq2, q0, q0, q0, q0, q0, q0,
    q0, q0, .ink 2 ip19, q0, q0, q0, .go [1] 0, q0, q0, q0, q0, q0, q0, q0, .go [1] 0, q0, q0, q0, .go [1] 0, q0, q0, q0,
    .go [0, 3] 3, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [] 1, q0,
    q0, q0, .go [] 1, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [1] 2, q0, q0, q0, .go [] 1, q0, q0, q0, q0, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [] 1, q0, q0, q0, q0, q0, q0, q0,
    q0, .lev 51 mp1, q0, .go [1] 2, q0, q0, q0, .go [1] 2, q0, q0, q0, q0, q0, q0, q0], .turn [1]
  [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true,
    true, false, true, true, true, true, true, false]
  2
  [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true]⟩

/-- What `planOf 3000 wayK6.start ++ litR` returns. -/
def plan3 : Plan := ⟨[q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .ink 2 ip20, q0, q0, q0, .go [1] 0, q0, q0,
    .ink 1 ip21, q0, q0, q0, q0, q0, .ink 1 ip22, q0, q0, q0, q0, q0, q0, .lev 4 mkA, .lev 1 mkA, q0, q0, q0, .go [1] 0,
    .ink 2 iq7, q0, q0, q0, q0, q0, .go [1, 1] 0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [1, 1, 1, 1] 0, .lev 21 mkM, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, .lev 9 mkA, q0, .ink 1 ip23, q0, .go [1, 1] 0, .lev 3 mkA, q0, q0, q0, .ink 1 iq7, q0,
    q0, q0, q0, q0, q0, q0, .go [1, 1, 1] 0, q0, q0, q0, q0, .ink 2 ip24, q0, q0, q0, q0, q0, q0, q0, .go [] 1, q0, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [] 1, q0, q0, q0, .go [1] 2, q0, q0, q0, q0, q0, q0, q0, q0,
    .lev 19 mkN, q0, .go [] 1, q0, q0, q0, q0, q0, q0, q0, q0, .lev 6 mkA, q0, .go [1] 2, q0, q0, q0, .go [1] 2, q0, q0, q0,
    q0, q0, q0, q0], .turn [1]
  [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true,
    true, false, true, true, true, true, true, false]
  2
  [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true]⟩

/-- What `planOf 3000 strG4` returns. -/
def plan4 : Plan := ⟨[q0, q0, q0, q0, .ink 2 iq2, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, q0, .go [1, 1, 1] 0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    .lev 24 mp2, q0, q0, q0, q0, .lev 3 mkA, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .lev 9 mc11, q0,
    q0, q0, .ink 1 iq2, q0, q0, q0, q0, q0, .ink 1 ip22, q0, .go [1, 1] 0, .ink 1 iq3, q0, q0, q0, .go [1] 0, q0, q0, q0,
    .ink 1 iq6, q0, q0, q0, .go [1] 0, q0, q0, q0, .ink 2 iq1, q0, q0, q0, q0, q0, q0, q0, q0, .ink 2 iq5, q0, q0, q0, q0,
    q0, q0, .lev 4 mkA, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [1] 0, .ink 2 ip24, q0, q0, q0, q0, .go [2] 2,
    .ink 2 iq3, q0, .go [1] 3, q0, q0, q0, .ink 2 iq7, q0, q0, q0, q0, q0, .go [] 1, .lev 4 mkA, q0, .go [1] 2, q0, .go [] 1,
    .ink 1 iq1, q0, q0, q0], .turn [1]
  [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, true, true, true, true, true, false]
  2
  [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true]⟩

/-- What `planOf 3000 strN3` returns. -/
def planN3 : Plan := ⟨[q0, q0, q0, .go [1, 1] 0, .ink 2 iq2, .ink 2 ip13, .ink 1 iq7, .ink 1 iq6, .ink 1 iq7, .ink 2 iq1,
    .ink 2 ip14, .ink 2 iq2], .calm⟩

/-- What `planOf 3000 strN5` returns. -/
def planN5 : Plan := ⟨[q0, q0, q0, .go [1, 1] 0, .ink 2 iq2, .ink 2 ip20, .ink 1 ip21, .ink 1 ip22], .calm⟩

/-- What `planOf 3000 flat 40 inOnes` returns. -/
def planOnes : Plan := ⟨[q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0,
    .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3,
    q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0,
    q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0,
    .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3,
    q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0,
    q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0,
    .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3,
    q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0,
    q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0,
    .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3,
    q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0,
    q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0, .ink 2 iq3, q0, q0, q0, q0, q0, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .lev 17 mp3, q0,
    q0, q0, q0, q0, q0, q0, q0, .ink 2 ip19, q0, q0, q0, q0, q0, q0, q0, q0, .lev 5 mkA, q0, q0, q0, q0, q0, q0, q0, q0, q0,
    q0, .lev 6 mkA, q0, q0, q0, q0, q0, q0, q0, .go [1] 0, .lev 5 mkA, q0, q0, q0, q0, .go [1] 0, .ink 2 ip25, q0, q0, q0,
    .ink 1 iq7, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .lev 11 mc1, q0, .go [1, 1,
    1] 0, q0, q0, .go [1, 1] 0, .ink 1 iq1, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [0] 2, .lev 8 mp4, q0,
    q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, q0, .go [] 1, .lev 9 mc1, q0, q0, q0, q0, .go [] 2, q0, q0, q0, q0,
    q0, .ink 1 ip26, q0, q0, q0, q0, q0, .go [] 1, .ink 1 iq6, q0, q0, q0, q0, q0, q0, q0, .ink 1 iq6, q0, .go [1] 2, q0, q0,
    q0, q0, q0, q0, q0, q0, .lev 6 mkA, q0], .turn [1]
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true]
  [true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, true, true, true, true, true, false]
  0
  [true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true]⟩

/-- An inert string. -/
def ir27 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true]
/-- The string behind `str1` at the left of the gap of 9.8 * 10^30 cells. -/
def strG5 : List Bool := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false,
    true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true]
/-- What `planOf 3000 strG5` returns. -/
def plan5 : Plan := ⟨[.lev 8 mkA, q0, q0, q0, .go [1] 1, q0, q0, .ink 3 iq7, q0, q0, q0, .ink 1 ir27, q0, q0, q0, q0, q0, q0,
    q0, q0, .lev 5 mkA, q0, q0, q0, q0, q0, q0, q0, q0, q0, .ink 2 iq5, q0, q0, q0, q0, q0, q0, .lev 4 mkA, q0, .go [] 1,
    .ink 1 iq2, q0, .go [1] 2, q0, .go [] 1, .ink 1 iq1, q0, q0, q0], .turn [1]
  [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, true, true, true, true, true, false]
  2
  [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true]⟩


/-! ## Strings without long repeats -/

/-- 0: calm, 1: more, 2: the block becomes a stock. -/
def Plan.kind (P : Plan) : Nat := match P.fin with
  | .calm => 0
  | .more _ => 1
  | .turn .. => 2

/-- Kind, packets, new levels, and the numbers of `any_words`. -/
def Plan.sum (P : Plan) : Nat × Nat × Nat × (Nat × Nat × Nat) := (P.kind, P.packets, levs P.prog, P.count)

/-- **The plans at the places of the real run**: kind, packets, new levels, and the numbers of `any_words`. -/
theorem plan2_ok : plan2.ok strG2 = true ∧ plan2.sum = (2, 207309, 6, (10, 24, 2)) := by decide +kernel
theorem plan3_ok : plan3.ok (wayK6.start ++ litR) = true ∧ plan3.sum = (2, 325085, 7, (17, 26, 2)) := by decide +kernel
theorem plan4_ok : plan4.ok strG4 = true ∧ plan4.sum = (2, 18114, 5, (12, 22, 2)) := by decide +kernel
theorem planN3_ok : planN3.ok strN3 = true ∧ planN3.sum = (0, 4, 0, (2, 2, 0)) := by decide +kernel
theorem planN5_ok : planN5.ok strN5 = true ∧ planN5.sum = (0, 4, 0, (2, 2, 0)) := by decide +kernel

theorem plan5_ok : plan5.ok strG5 = true ∧ plan5.sum = (2, 948, 3, (3, 8, 2)) := by decide +kernel

/-- **The gap of 9.8 * 10^30 cells.**  The string left of it is `str1` (GapCopies.lean, k copies of a word of 16 cells) and then `strG5`.  Every packet passes `str1` and leaves it as it was, so
the plan of `strG5` counts: 948 packets later the block behind it is a stock, for every k. -/
theorem place5 {k : Nat} (hk : 40 ≤ k) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} (he : endP plan5 m as b l = some (C, e, l')) (L : Tape)
    (z : Nat) (R : Tape) : ∃ t f, 948 ≤ t ∧ Row 3 f ∧ steps t ⟨app tailD (den k str1 (app strG5 (encN l L))), z1 (4 * 948 + 4 + z) R, .D⟩ =
      some ⟨app tailD (den k str1 (f (app C (rep m wL (app e (encN l' L)))))), z1 (4 + z) R, .D⟩ := by
  obtain ⟨o, s⟩ := plan5_ok
  simp only [Plan.sum, Prod.mk.injEq] at s
  obtain ⟨f, r, t⟩ := endP_trips o he L
  rw [s.2.1] at t; rw [s.2.2.1] at r
  obtain ⟨n, h1, h2⟩ := gap_trips (thru_trips thru1_ok hk 948 t) z R
  exact ⟨n, f, h1, r, h2⟩

/-! ## A long run of ones -/

theorem preOnes_ok : exS preOnes strOnes = some (shift 2 inOnes) := by decide +kernel
theorem loopOnes_ok : exS loopOnes inOnes = some (shift 1 inOnes) := by decide +kernel
theorem costOnes : costS preOnes = 17 ∧ levS preOnes = 0 ∧ costS loopOnes = 6 ∧ levS loopOnes = 0 := by decide +kernel
theorem evOnes : evP preOnes = sc (List.replicate 0 1) 0 ∧ evP loopOnes = sc (List.replicate 0 1) 0 := by decide +kernel

/-- **Ones become inert strings**: j turns of the loop take 6 j packets and 14 j ones.  Nothing behind the ones changes. -/
theorem ones_trips {k j : Nat} (hk : kMin + 2 + j ≤ k) (Y : Tape) :
    ∃ f, Row 0 f ∧ Trips (17 + 6 * j) (den k strOnes Y) (f (den (k - 2 - j) inOnes Y)) := by
  obtain ⟨c1, c2, c3, c4⟩ := costOnes
  obtain ⟨f1, r1, t1⟩ := exS_ones preOnes_ok evOnes.1 (k := k) (by omega) (Y := Y) rfl
  obtain ⟨f2, r2, t2⟩ := loop_iter loopOnes_ok evOnes.2 j (k := k - 2) (by omega) (Y := Y) (by rw [Nat.zero_mul]; rfl)
  rw [c1, den_shift] at t1
  rw [c2] at r1
  rw [c3, c4, loopCost_zero, Nat.one_mul] at t2
  rw [c4, Nat.zero_mul] at r2
  obtain ⟨f3, r3, t3⟩ := r1.trips t2
  rw [Nat.pow_zero, Nat.one_mul] at t3
  exact ⟨_, r3.comp r2, Trips.add t1 t3⟩

/-- The plan for the last 40 pieces of the run. -/
theorem planOnes_ok : planOnes.ok (flat 40 inOnes) = true ∧ planOnes.sum = (2, 764924, 8, (10, 17, 0)) := by decide +kernel

/-- **A run of ones and then a stock**, for every k: with 14 k + 13 ones in the string, 6 k + 764689 packets later the block behind the string is a stock of m words. -/
theorem ones_gap {k : Nat} (hk : 42 ≤ k) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool}
    (he : endP planOnes m as b l = some (C, e, l')) (L : Tape) (z : Nat) (R : Tape) :
    ∃ t f, 6 * k + 764689 ≤ t ∧ Row 8 f ∧ steps t ⟨app tailD (den k strOnes (encN l L)), z1 (4 * (6 * k + 764689) + 4 + z) R, .D⟩ =
      some ⟨app tailD (f (app C (rep m wL (app e (encN l' L))))), z1 (4 + z) R, .D⟩ := by
  obtain ⟨o, s⟩ := planOnes_ok
  simp only [Plan.sum, Prod.mk.injEq] at s
  obtain ⟨f1, r1, t1⟩ := ones_trips (k := k) (j := k - 42) (by show 40 + 2 + (k - 42) ≤ k; omega) (encN l L)
  obtain ⟨f2, r2, t2⟩ := endP_trips o he L
  rw [show planOnes.packets = 764924 from s.2.1, flat_den] at t2
  rw [show levs planOnes.prog = 8 from s.2.2.1] at r2
  rw [show k - 2 - (k - 42) = 40 by omega] at t1
  obtain ⟨f3, r3, t3⟩ := r1.trips t2
  have t4 := Trips.add t1 t3
  rw [Nat.pow_zero, Nat.one_mul, show 17 + 6 * (k - 42) + 764924 = 6 * k + 764689 by omega] at t4
  obtain ⟨n, h1, h2⟩ := gap_trips t4 z R
  exact ⟨n, _, h1, r3.comp r2, h2⟩

/-- **The number of words** for all these stocks, with N words and digit d in the block when the string is reached for the first time: 3 m = 2 N + d mod 2 - c - t, where t < 6 when
the conversion stops with fewer than 3 words left. -/
theorem place_words {P : Plan} {x p v s t j : Nat} (h : P.sum = (x, p, v, (s, t, j))) {m : Nat} {as : List Nat} {b d N : Nat} {r l' : List It}
    {C e : List Bool} (hd : d < 4) (he : endP P m as b (It.lev d N :: r) = some (C, e, l')) :
    ∃ q, 3 * (m + j) + q + 2 * t = 2 * N + d % 2 + 3 * s := by
  simp only [Plan.sum, Prod.mk.injEq] at h
  obtain ⟨-, -, -, h⟩ := h
  have := any_words hd he
  rwa [h] at this

/-! ## The first gap after the collapse -/

theorem preG1_ok : exS preG1 strG1 = some (shift 7 inG1) := by decide +kernel
theorem loopG1_ok : exS loopG1 inG1 = some (shift 8 inG1) := by decide +kernel
theorem costG1 : costS preG1 = 660380 ∧ levS preG1 = 8 ∧ costS loopG1 = 1640 ∧ levS loopG1 = 3 := by decide +kernel
theorem evG1 : evP preG1 = sc (List.replicate 0 1) 0 ∧ evP loopG1 = sc (List.replicate 0 1) 0 := by decide +kernel
theorem moreG1_ok : ((exS moreG1 [.lit (flat 42 inG1)]).isSome && costS moreG1 == 106600 && levS moreG1 == 6 && evP moreG1 == sc (List.replicate 0 1) 0) = true := by
  decide +kernel

/-- **No stock in the first gap.**  After the collapse 105 copies of a word stand in the string left of the gap.  Even 3.07 * 10^22 packets do not reach the block Y behind the string, and
the gap, 48527330820030644363101 cells long, has room for 1.22 * 10^22 only. -/
theorem first_open (Y : Tape) : ∃ f T S, Row 35 f ∧ 48527330820030644363101 < 4 * T ∧ Trips T (den 105 strG1 Y) (f (den kMin S Y)) := by
  obtain ⟨c1, c2, c3, c4⟩ := costG1
  obtain ⟨f1, r1, t1⟩ := exS_ones preG1_ok evG1.1 (k := 105) (by decide) (Y := Y) rfl
  obtain ⟨f2, r2, t2⟩ := loop_iter loopG1_ok evG1.2 7 (k := 98) (by decide) (Y := Y) (by rw [Nat.zero_mul]; rfl)
  have m := moreG1_ok
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at m
  obtain ⟨⟨⟨⟨S, m1⟩, m2⟩, m3⟩, m4⟩ := m
  obtain ⟨f3, r3, t3⟩ := exS_ones m1 m4 (k := kMin) (Nat.le_refl _) (Y := Y) rfl
  rw [den_shift] at t1
  rw [show den kMin [.lit (flat 42 inG1)] Y = den 42 inG1 Y from flat_den 42 Y inG1, m2] at t3
  rw [c1] at t1; rw [c2] at r1; rw [c3, c4] at t2; rw [c4] at r2; rw [m3] at r3
  obtain ⟨f4, r4, t4⟩ := r2.trips t3
  obtain ⟨f5, r5, t5⟩ := r1.trips (Trips.add t2 t4)
  exact ⟨_, _, S, r5.comp (r4.comp r3), by decide, Trips.add t1 t5⟩

end H60438

#print axioms H60438.plan4_ok
#print axioms H60438.place5
#print axioms H60438.ones_gap
#print axioms H60438.place_words
#print axioms H60438.first_open
