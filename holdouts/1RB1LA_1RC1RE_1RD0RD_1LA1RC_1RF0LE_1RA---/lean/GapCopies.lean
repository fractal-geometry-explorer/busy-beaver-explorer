import Copies

/-!
# Two gaps with many copies of a word on their left: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the lists of commands and the strings (`pre1`, `loop1`, ...) are read off runs with k copies, and Lean checks them for every k (`ok1`, ...).

The second and third string K that the real run meets after its collapse have about 10^29 and 10^31 copies of a word left of the gap.

* `first_gap`: after 134 carries the packets run in a loop, and every turn (5 carries, 2 copies) needs 4^7 * 5 packets.
* `first_stock10`, `first_stock11`: if the gap is long enough for all copies, the block behind them becomes a stock at the end.
* `second_gap`: every copy sends one packet to the block, and 6 carries later the block is turned into a stock.  Copies of a new word stand in front of it.
* `second_rounds`: these copies are used up like a stock: 14 of them for every 7 new levels.
* `second_gap_counter`, `second_words`: the same over a counter, and the number of words.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## The strings and lists of commands -/

/-- A marker. -/
def mc0 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true], [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true]⟩
/-- A marker. -/
def mc1 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true]⟩
/-- A marker. -/
def mc2 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true]⟩
/-- A marker. -/
def mc3 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true], [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true]⟩
/-- A marker. -/
def mc4 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]⟩
/-- A marker. -/
def mc5 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true]⟩
/-- A marker. -/
def mc6 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true], [false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true]⟩
/-- A marker. -/
def mc7 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true], [false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true]⟩
/-- A marker. -/
def mc8 : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]⟩
/-- A marker. -/
def mc9 : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]⟩
def ic0 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true]
def ic1 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
def ic2 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
def ic3 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
def ic4 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
def ic5 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true]
def ic6 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true]
def ic7 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true]
def ic8 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true]
def ic9 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true]
def ic10 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true]
def ic11 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]
def ic12 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]
def ic13 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true]
def ic14 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true]
def ic15 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]
def ic16 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true]
def ic17 : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true]
def ic18 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
def ic19 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true]
def ic20 : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- A carry that a window run settles. -/
def g0 : COp := .go [.run]

/-- A packet through `str1`. -/
def thru1 : List COp := [.go [.run, .zipL 7, .ent, .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run], .re (.rotB 15),
    .re (.at (.at .cat))]

/-- What stands left of the first gap: 10^29 copies of a word of 16 cells. -/
def str1 : List Seg := [.lit [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true], .cop [true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true] 0, .lit [true, true, false, true, true, true, true, true, true, true,
    false, true]]

/-- The same left of the second gap: words of 38 cells. -/
def str2 : List Seg := [.lit [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true], .cop [true, true, false, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true] 0]

/-- A packet through `str2`. -/
def thru2 : List COp := [.go [.run, .reL .un, .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .run]]

/-- From the end of the way over the string K to the loop: 134 carries, 10 copies. -/
def pre1 : List COp := [g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .ink 2 ic0, g0, g0, g0, .go [.run, .zipL 7, .ent,
    .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run], .re (.rotB 15), .re (.at (.at .cat)), g0, g0, .ink 1 ic1, g0, g0,
    g0, g0, g0, .ink 1 ic2, g0, g0, g0, g0, g0, g0, .lev 4 mkA, .lev 1 mkA, .go [.run, .zipL 7, .ent, .run, .pull, .ent,
    .run, .pkt, .run, .zipR 4, .run, .zipL 8, .ent, .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent,
    .run], .re (.rotB 15), .re (.at (.at .cat)), g0, g0, g0, .ink 2 ic3, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, .go [.run, .zipL 7, .ent, .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run],
    .re (.rotB 15), .re (.at (.at .cat)), g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, .lev 21 mc0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 9 mc1, g0, g0, .go [.run,
    .zipL 7, .ent, .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run, .zipL 8, .ent, .run, .pull,
    .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run], .re (.rotB 15), .re (.at (.at .cat)), g0, g0, g0, g0,
    .ink 1 ic4, g0, g0, g0, g0, g0, .ink 2 ic5, g0, g0, g0, g0, .lev 3 mkA, g0, g0, g0, .go [.run, .zipL 7, .ent, .run,
    .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run, .zipL 8, .ent, .run, .pull, .ent, .run, .pkt, .run,
    .zipR 4, .run, .reL .un, .ent, .run], .lev 3 mkA, .re (.rotB 15), .re (.at (.at .cat)), g0, g0, .go [.run, .zipL 7, .ent,
    .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run], .ink 1 ic3, .re (.rotB 15),
    .re (.at (.at .cat)), g0, g0, g0, .go [.run, .zipL 7, .ent, .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un,
    .ent, .run], .ink 2 ic6, .re (.rotB 15), .re (.at (.at .cat)), g0, .go [.run, .zipL 7, .ent, .run, .pull, .ent, .run,
    .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run], .re (.rotB 15), .re (.at (.at .cat)), g0, g0, g0, g0, g0, g0, g0,
    .go [.run, .zipL 7, .ent, .run, .pull, .ent, .run, .pkt, .run, .zipR 4, .run, .reL .un, .ent, .run], .re (.rotB 15),
    .re (.at (.at .cat)), g0, g0, g0, g0, g0, g0, g0, g0, .lev 10 mc2]

/-- A turn of the loop: 5 carries, 2 copies. -/
def loop1 : List COp := [g0, .go [.run, .reL .un, .ent, .run], .go [.run, .zipL 7, .ent, .run, .pull, .ent, .run, .pkt, .run,
    .zipR 4, .run, .reL .un, .ent, .run], .re (.rotB 15), .re (.at (.at .cat)), g0, g0, .ink 1 ic7]

/-- The tape in the loop. -/
def in1 : List Seg := [.lit [true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true], .cop [true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true] 0, .lit [true, true, false, true, true, true, true,
    true, true, true, false, true]]

/-- After it, up to the stock. -/
def fin40 : List Seg := [.lit [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false,
    true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, false, true, false, true]]

/-- The last 40 copies and the conversion. -/
def end40 : List COp := [g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull,
    .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0,
    g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0,
    g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent,
    .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0,
    .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0,
    .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run,
    .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0,
    .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0,
    .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run,
    .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0,
    .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0,
    .ink 1 ic7, g0, .go [.run, .pull, .ent, .run, .pull, .ent, .run, .pkt, .run, .pull, .ent, .run, .pull, .ent, .run], g0,
    g0, .go [.run, .pull, .ent, .run], .ink 1 ic8, g0, g0, g0, g0, g0, g0, g0, .go [.run, .pull, .ent, .run], .lev 5 mkA, g0,
    g0, g0, g0, g0, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .conv, .run]]

/-- After it, up to the stock. -/
def fin41 : List Seg := [.lit [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]]

/-- The last 41 copies and the conversion. -/
def end41 : List COp := [g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull,
    .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0,
    g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0,
    g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent,
    .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0,
    .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0,
    .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run,
    .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0,
    .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0,
    .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run,
    .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0,
    .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0, .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run], g0, g0,
    .ink 1 ic7, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .run, .pull, .ent, .run, .pull, .ent, .run, .pkt, .run, .pull,
    .ent, .run, .pull, .ent, .run], g0, g0, .ink 1 ic7, g0, g0, g0, .go [.run, .pull, .ent, .run, .pkt, .conv, .run, .pullw,
    .ent, .run, .pullw, .ent, .run, .pullw, .ent, .run, .pullw, .ent, .run]]

/-- 129 carries, the one in which every copy sends a packet, five more, and the conversion. -/
def all2 : List COp := [g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .ink 2 ic0, g0, g0, g0, .go [.run, .reL .un,
    .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .run], g0, g0, .ink 1 ic1, g0, g0, g0, g0, g0, .ink 1 ic2, g0,
    g0, g0, g0, g0, g0, .lev 4 mkA, .lev 1 mkA, g0, g0, g0, .go [.run, .reL .un, .reL (.cut 6), .ent, .run, .pktQ,
    .reL .rollB, .reL .nil, .run], .ink 2 ic3, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, .go [.run, .reL .un, .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .run], g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .run, .reL .un,
    .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 43 mc3, g0, g0, g0, g0, g0, g0, .ink 2 ic9, g0, g0, g0, g0, g0, g0,
    .go [.run, .reL .un, .ent, .run, .reL .un, .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .run, .reL .un,
    .ent, .run, .reL .un, .reL (.cut 6), .ent, .run, .pktQ, .reL .rollB, .reL .nil, .zipW 61 3, .run, .pull, .ent, .run,
    .pull, .ent, .run, .pkt, .run, .pull, .ent, .run, .pull, .ent, .run, .pull, .ent, .run, .pkt, .run, .pull, .ent, .run,
    .pull, .ent, .run, .zipR 4, .run, .reL .un, .ent, .run], .re (.at .rollA), .re (.at .rollA), .ink 2 ic2, g0, g0, g0, g0,
    g0, .go [.run, .zipL 32, .ent, .run, .pull, .ent, .run, .pkt, .conv, .run, .pullw, .ent, .run, .pullw, .ent, .run,
    .pullw, .ent, .run, .pullw, .ent, .run, .pullw, .ent, .run, .zipR 0, .reL .nil, .run, .reL .un, .ent, .run, .reL .un,
    .ent, .run]]

/-- After it: copies of another word in front of the stock. -/
def fin2 : List Seg := [.lit [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, true], .cop [true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, true] 4, .lit [true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true]]

/-- From the conversion to rounds: 221 carries, 14 copies. -/
def post2 : List COp := [g0, g0, g0, .ink 2 ic10, g0, g0, g0, g0, g0, g0, g0, .ink 2 ic4, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, .ink 2 ic11, g0, g0, g0, g0, g0, g0, g0, g0, .ink 2 ic4, g0, g0, g0, g0, g0, g0, .ink 2 ic9, g0, g0, g0, g0, g0,
    g0, .ink 1 ic12, g0, .go [.run, .reL .un, .ent, .run], g0, g0, .go [.run, .reL .un, .ent, .run], .ink 1 ic8, g0, g0, g0,
    g0, g0, g0, g0, .ink 2 ic9, g0, g0, g0, g0, .ink 2 ic5, g0, g0, .lev 2 mkA, .go [.run, .reL .un, .ent, .run], g0, g0, g0,
    .go [.run, .reL .un, .ent, .run], g0, g0, .go [.run, .reL .un, .ent, .run], .ink 2 ic13, g0, g0, g0, g0, g0, .go [.run,
    .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, .lev 18 mc4, g0, g0, g0, .ink 1 ic2, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0,
    .ink 2 ic14, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, .ink 2 ic15, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, .lev 6 mkA, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run],
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0,
    .lev 19 mc5, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .lev 4 mkA, g0, g0, g0, g0, g0, .go [.run, .reL .un,
    .ent, .run], .ink 2 ic2, g0, g0, g0, .ink 1 ic16, g0, g0, g0, g0, g0, g0, g0, g0, .ink 1 ic15, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, .go [.run, .reL .un, .ent, .run], .lev 6 mkA, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 7 mkA, g0,
    g0, .go [.run, .reL .un, .ent, .run], .ink 1 ic17, g0, g0, g0, g0, g0, g0, .lev 4 mc6]

/-- A round: 243 carries, 14 copies. -/
def loop2 : List COp := [g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 1 ic16, g0, g0, .go [.run, .reL .un, .ent, .run],
    .ink 1 ic3, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, .ink 1 ic18,
    g0, g0, g0, g0, g0, .ink 1 ic2, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 6 mkA, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, .lev 7 mc1, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .lev 15 mc7, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run],
    .ink 2 ic9, g0, g0, g0, g0, g0, g0, g0, g0, g0, .ink 2 ic12, g0, g0, g0, g0, g0, g0, .lev 4 mkA, g0, g0, .ink 1 ic5, g0,
    g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .lev 6 mkA, g0, g0, g0, .go [.run, .reL .un, .ent, .run],
    .ink 1 ic3, g0, g0, g0, g0, g0, g0, g0, .ink 1 ic12, g0, g0, g0, g0, g0, g0, g0, .ink 2 ic19, g0, .go [.run, .reL .un,
    .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    .lev 26 mc8, g0, g0, g0, g0, g0, .ink 2 ic6, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], .ink 1 ic10, g0, g0, g0,
    g0, .ink 2 ic3, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, .go [.run, .reL .un, .ent, .run], g0,
    g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0, g0,
    .go [.run, .reL .un, .ent, .run], .lev 26 mc9, g0, g0, g0, g0, .ink 2 ic5, g0, g0, .go [.run, .reL .un, .ent, .run],
    .ink 1 ic4, g0, g0, g0, .ink 1 ic20]

/-- The tape at a round. -/
def in2 : List Seg := [.lit [true, true, false, true, false, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, true], .cop [true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, true] 0, .lit [true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true]]

/-! ## What the lists ask of the tape on the left -/

inductive Ev where
  | u | w | p | many (a : Nat) | conv
  deriving DecidableEq

def evC : Cmd → List Ev
  | .pull => [.u]
  | .pullw => [.w]
  | .pkt => [.p]
  | .pktQ => [.u, .p]
  | .zipW _ a => [.many a]
  | .conv => [.conv]
  | _ => []

def evP : List COp → List Ev
  | [] => []
  | .go cs :: p => cs.flatMap evC ++ evP p
  | _ :: p => evP p

def RE1 (k M : Nat) : Ev → Tape → Tape → Prop
  | .u, Y, Y' => Y = app uL Y'
  | .w, Y, Y' => Y = app wL Y'
  | .p, Y, Y' => V Y Y'
  | .many a, Y, Y' => Trips (k - a) Y Y'
  | .conv, Y, Y' => Conv M Y Y'

def RE (k M : Nat) : List Ev → Tape → Tape → Prop
  | [], Y, Y' => Y = Y'
  | e :: l, Y, Y' => ∃ Y1, RE1 k M e Y Y1 ∧ RE k M l Y1 Y'

theorem RE.append {k M : Nat} : ∀ (a : List Ev) {b : List Ev} {X Z : Tape}, RE k M (a ++ b) X Z ↔ ∃ Y, RE k M a X Y ∧ RE k M b Y Z
  | [], b, X, Z => ⟨fun h => ⟨X, rfl, h⟩, fun ⟨Y, h, h2⟩ => by cases (show X = Y from h); exact h2⟩
  | e :: a, b, X, Z => by
    constructor
    · rintro ⟨Y1, h1, h2⟩
      obtain ⟨Y, h3, h4⟩ := (RE.append a).mp h2
      exact ⟨Y, ⟨Y1, h1, h3⟩, h4⟩
    · rintro ⟨Y, ⟨Y1, h1, h3⟩, h4⟩
      exact ⟨Y1, h1, (RE.append a).mpr ⟨Y, h3, h4⟩⟩

theorem RC_of {k M : Nat} : ∀ (cs : List Cmd) {Y Y' : Tape}, RE k M (cs.flatMap evC) Y Y' → RC k M cs Y Y'
  | [], _, _, h => h
  | c :: cs, Y, Y', h => by
    rw [List.flatMap_cons] at h
    obtain ⟨Y1, h1, h2⟩ := (RE.append _).mp h
    refine ⟨Y1, ?_, RC_of cs h2⟩
    cases c <;> first
      | exact h1
      | (obtain ⟨Z, h3, h4⟩ := h1; cases (show Z = Y1 from h4); exact h3)
      | (obtain ⟨Z, h3, Z2, h4, h5⟩ := h1; cases (show Z2 = Y1 from h5); exact ⟨Z, h3, h4⟩)

theorem RS_of {k M : Nat} : ∀ (p : List COp) {Y Y' : Tape}, RE k M (evP p) Y Y' → RS k M p Y Y'
  | [], _, _, h => h
  | .go cs :: p, _, _, h => by
    obtain ⟨Y1, h1, h2⟩ := (RE.append _).mp h
    exact ⟨Y1, RC_of cs h1, RS_of p h2⟩
  | .lev _ _ :: p, _, _, h => RS_of p h
  | .ink _ _ :: p, _, _, h => RS_of p h
  | .re _ :: p, _, _, h => RS_of p h

/-- `Resp as b` as a list. -/
def sc : List Nat → Nat → List Ev
  | [], b => List.replicate b .u
  | a :: as, b => List.replicate a .u ++ .p :: sc as b

theorem RE_us {k M : Nat} : ∀ (a : Nat) (Y : Tape), RE k M (List.replicate a .u) (rep a uL Y) Y
  | 0, _ => rfl
  | a + 1, Y => ⟨rep a uL Y, rfl, RE_us a Y⟩

theorem RE_ws {k M : Nat} : ∀ (a : Nat) (Y : Tape), RE k M (List.replicate a .w) (rep a wL Y) Y
  | 0, _ => rfl
  | a + 1, Y => ⟨rep a wL Y, rfl, RE_ws a Y⟩

theorem RE_resp {k M : Nat} : ∀ (as : List Nat) {b : Nat} {Y Y' : Tape}, Resp as b Y Y' → RE k M (sc as b) Y Y'
  | [], b, Y, Y', h => by cases (show Y = rep b uL Y' from h); exact RE_us b Y'
  | a :: as, b, Y, Y', ⟨Y1, ⟨Z, h1, h2⟩, h3⟩ => by
    subst h1; exact (RE.append _).mpr ⟨Z, RE_us a Z, Y1, h2, RE_resp as h3⟩

theorem RE_ones {k M n : Nat} {Y Y' : Tape} (h : Trips n Y Y') : RE k M (sc (List.replicate n 1) 0) Y Y' :=
  RE_resp _ (resp_ones _ (by simp) (by simpa using h))

/-- **A checked list whose packets take one word each.** -/
theorem exS_ones {p : List COp} {S S' : List Seg} (h : exS p S = some S') {e : Nat} (he : evP p = sc (List.replicate e 1) 0) {k : Nat} (hk : kMin ≤ k)
    {Y Y' : Tape} (hy : Trips e Y Y') : ∃ f, Row (levS p) f ∧ Trips (costS p) (den k S Y) (f (den k S' Y')) :=
  exS_cost (M := 0) hk p h (RS_of p (he ▸ RE_ones hy))

/-! ## Loops -/

/-- c copies less. -/
def shift (c : Nat) : List Seg → List Seg
  | [] => []
  | .lit w :: S => .lit w :: shift c S
  | .cop w a :: S => .cop w (a + c) :: shift c S

theorem den_shift (c k : Nat) (T : Tape) : ∀ S : List Seg, den k (shift c S) T = den (k - c) S T
  | [] => rfl
  | .lit w :: S => by simp only [shift, den, den_shift c k T S]
  | .cop w a :: S => by simp only [shift, den, den_shift c k T S]; rw [show k - (a + c) = k - c - a by omega]

/-- The packets for j turns, when a turn takes t packets and makes v levels. -/
def loopCost (t v : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => t + 4 ^ v * loopCost t v j

theorem loopCost_zero (t j : Nat) : loopCost t 0 j = t * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [loopCost, ih, Nat.pow_zero, Nat.one_mul, Nat.mul_succ, Nat.add_comm]

/-- **A loop**: a list that comes back to its tape with c copies less can be repeated as long as the copies last. -/
theorem loop_iter {p : List COp} {S : List Seg} {c e : Nat} (h : exS p S = some (shift c S)) (he : evP p = sc (List.replicate e 1) 0) :
    ∀ (j : Nat) {k : Nat}, kMin + c * j ≤ k → ∀ {Y Y' : Tape}, Trips (e * j) Y Y' →
    ∃ f, Row (levS p * j) f ∧ Trips (loopCost (costS p) (levS p) j) (den k S Y) (f (den (k - c * j) S Y'))
  | 0, k, _, Y, Y', hy => by cases hy; exact ⟨id, .nil, by rw [Nat.mul_zero, Nat.sub_zero]; rfl⟩
  | j + 1, k, hk, Y, Y', hy => by
    rw [Nat.mul_succ] at hk
    rw [Nat.mul_succ, Nat.add_comm] at hy
    obtain ⟨Y1, h1, h2⟩ := Trips.split hy
    obtain ⟨f1, r1, t1⟩ := exS_ones h he (k := k) (by omega) h1
    obtain ⟨f2, r2, t2⟩ := loop_iter h he j (k := k - c) (by omega) h2
    rw [den_shift] at t1
    obtain ⟨f3, r3, t3⟩ := r1.trips t2
    refine ⟨_, (show levS p + levS p * j = levS p * (j + 1) by rw [Nat.mul_succ, Nat.add_comm]) ▸ r3.comp r2, ?_⟩
    rw [show k - c * (j + 1) = k - c - c * j by rw [Nat.mul_succ]; omega]
    exact Trips.add t1 t3

/-! ## Over the string and into the new gap -/

/-- **Any packets after the way over a string.**  The head is in a gap, 4 n + `dist` cells before the string; after the way over it the new gap has room for t packets. -/
theorem gap_any {G : Way} (hG : G.ok = true) (hd : 4 ≤ G.dist) {n t : Nat} {X X1 Y Z : Tape} (ha : Trips n X X1) (hx : Resp G.as 0 X1 Y) {T M : Tape}
    (hT : Turns T M) (K : Nat) (ns : List Nat) (ht : Trips t (app G.start Y) Z) (hK : 4 * t + 2 ≤ 6 * K) :
    ∃ s, n + t ≤ s ∧ steps s ⟨app tailD X, z1 (4 * n + G.dist) (app G.str (app vR (rowE (K :: ns) T))), .D⟩ =
      some ⟨app tailD Z, z1 (6 * K + 2 - 4 * t) (marksE ns M), .D⟩ := by
  obtain ⟨s1, l1, e1⟩ := gap_trips ha (G.dist - 4) (app G.str (app vR (rowE (K :: ns) T)))
  rw [show 4 * n + 4 + (G.dist - 4) = 4 * n + G.dist by omega, show 4 + (G.dist - 4) = G.dist by omega] at e1
  obtain ⟨s2, e2⟩ := way_over hG hx hT K ns
  obtain ⟨s5, l5, e6⟩ := gap_trips ht (6 * K - 2 - 4 * t) (marksE ns M)
  rw [show 4 * t + 4 + (6 * K - 2 - 4 * t) = 6 * K + 2 by omega, show 4 + (6 * K - 2 - 4 * t) = 6 * K + 2 - 4 * t by omega] at e6
  exact ⟨s1 + s2 + s5, by omega, steps_seq trans (steps_seq trans e1 e2) e6⟩

/-- A carry that leaves the string as it was, up to the way it is written. -/
def thruOk : List COp → List Seg → Bool
  | .go cs :: p, S => decide (cs.flatMap evC = [.u, .p]) && decide ((goS cs S).bind (res p) = some S)
  | _, _ => false
where res : List COp → List Seg → Option (List Seg)
  | [], S => some S
  | .re r :: p, S => (re r S).bind (res p)
  | _, _ => none

theorem res_sound {k : Nat} (hk : kMin ≤ k) (T : Tape) : ∀ (p : List COp) {S S' : List Seg}, thruOk.res p S = some S' → den k S T = den k S' T
  | [], S, S', h => by simp only [thruOk.res, Option.some.injEq] at h; rw [h]
  | .re r :: p, S, S', h => by
    obtain ⟨S1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [re_sound r h1 hk T]; exact res_sound hk T p h2
  | .go _ :: _, _, _, h => by simp [thruOk.res] at h
  | .lev _ _ :: _, _, _, h => by simp [thruOk.res] at h
  | .ink _ _ :: _, _, _, h => by simp [thruOk.res] at h

theorem thru_trips {p : List COp} {S : List Seg} (h : thruOk p S = true) {k : Nat} (hk : kMin ≤ k) : ∀ (n : Nat) {Y Y' : Tape}, Trips n Y Y' →
    Trips n (den k S Y) (den k S Y')
  | 0, Y, Y', hy => by cases hy; rfl
  | n + 1, Y, Y', ⟨Y1, ⟨Z, h1, h2⟩, hy⟩ => by
    unfold thruOk at h
    split at h
    · rename_i S1 cs p1
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      obtain ⟨S2, h3, h4⟩ := Option.bind_eq_some_iff.mp h.2
      have h5 := goS_sound (M := 0) hk h3 (RC_of cs (by rw [h.1]; exact ⟨Z, h1, Y1, h2, rfl⟩))
      rw [res_sound hk Y1 _ h4] at h5
      exact ⟨_, h5, thru_trips (p := .go cs :: p1) (by simp only [thruOk, Bool.and_eq_true, decide_eq_true_eq]; exact h) hk n hy⟩
    · cases h

/-! ## The first gap -/

/-- The start string of the way over K in front. -/
def onK (S : List Seg) : List Seg := match S with
  | .lit w :: S => .lit (wayK6.start ++ w) :: S
  | S => S

theorem onK1 (k : Nat) (Y : Tape) : app wayK6.start (den k str1 Y) = den k (onK str1) Y := by simp only [str1, onK, den, app_app]
theorem onK2 (k : Nat) (Y : Tape) : app wayK6.start (den k str2 Y) = den k (onK str2) Y := by simp only [str2, onK, den, app_app]

theorem way_ok : wayK6.ok = true := by decide +kernel
theorem thru1_ok : thruOk thru1 str1 = true := by decide +kernel
theorem pre1_ok : exS pre1 (onK str1) = some (shift 10 in1) := by decide +kernel
theorem loop1_ok : exS loop1 in1 = some (shift 2 in1) := by decide +kernel
theorem cost1 : costS pre1 = 112349 ∧ levS pre1 = 7 ∧ costS loop1 = 5 ∧ levS loop1 = 0 := by decide +kernel
theorem ev1 : evP pre1 = sc (List.replicate 12 1) 0 ∧ evP loop1 = sc (List.replicate 1 1) 0 := by decide +kernel

/-- The packets for j turns in the first gap. -/
def packets1 (j : Nat) : Nat := 112349 + 4 ^ 7 * (5 * j)

/-- j turns of the loop, from the end of the way over the string. -/
theorem first_trips {k j : Nat} (hk : kMin + 10 + 2 * j ≤ k) {Y Y' : Tape} (hy : Trips (12 + j) Y Y') :
    ∃ f, Row 7 f ∧ Trips (packets1 j) (app wayK6.start (den k str1 Y)) (f (den (k - 10 - 2 * j) in1 Y')) := by
  obtain ⟨Y1, h1, h2⟩ := Trips.split hy
  obtain ⟨c1, c2, c3, c4⟩ := cost1
  obtain ⟨f1, r1, t1⟩ := exS_ones pre1_ok ev1.1 (k := k) (by omega) h1
  obtain ⟨f2, r2, t2⟩ := loop_iter loop1_ok ev1.2 j (k := k - 10) (by omega) (by rwa [Nat.one_mul])
  rw [c1, den_shift] at t1
  rw [c2] at r1
  rw [c3, c4, loopCost_zero] at t2
  rw [c4, Nat.zero_mul] at r2
  obtain ⟨f3, r3, t3⟩ := r1.trips t2
  rw [onK1]
  exact ⟨_, r3.comp r2, Trips.add t1 t3⟩

/-- **The first gap.**  Left of the gap stand `str1` with k copies and a tape Y that answers the packets.  After the string K the head is in a new gap; `packets1 j` packets
later there are 7 new levels, and k - 10 - 2 j copies are left.  Nothing else has changed on the left, and no stock has been made. -/
theorem first_gap {n k j : Nat} (hk : kMin + 10 + 2 * j ≤ k) {Y Y' : Tape} (hy : Trips (n + 2 + (12 + j)) Y Y') {T M : Tape} (hT : Turns T M)
    (K : Nat) (ns : List Nat) (hK : 4 * packets1 j + 2 ≤ 6 * K) :
    ∃ s f, n + packets1 j ≤ s ∧ Row 7 f ∧
      steps s ⟨app tailD (den k str1 Y), z1 (4 * n + 6) (app KR (app vR (rowE (K :: ns) T))), .D⟩ =
        some ⟨app tailD (f (den (k - 10 - 2 * j) in1 Y')), z1 (6 * K + 2 - 4 * packets1 j) (marksE ns M), .D⟩ := by
  obtain ⟨Y2, h1, h2⟩ := Trips.split hy
  obtain ⟨Y1, h0, h1⟩ := Trips.split h1
  obtain ⟨f, r, t⟩ := first_trips hk h2
  have a := thru_trips thru1_ok (k := k) (by omega) n h0
  have b := thru_trips thru1_ok (k := k) (by omega) 2 h1
  obtain ⟨s, l, e⟩ := gap_any way_ok (by decide) a (resp_ones [1, 1] rfl b) hT K ns t hK
  exact ⟨s, f, l, r, e⟩

/-- Plain cells for a tape with m copies. -/
def flat (m : Nat) : List Seg → List Bool
  | [] => []
  | .lit w :: S => w ++ flat m S
  | .cop w a :: S => Nat.rec [] (fun _ l => w ++ l) (m - a) ++ flat m S

theorem flat_den (m : Nat) (T : Tape) : ∀ S : List Seg, app (flat m S) T = den m S T
  | [] => rfl
  | .lit w :: S => by simp only [flat, den, ← app_app, flat_den m T S]
  | .cop w a :: S => by
    simp only [flat, den, ← app_app, flat_den m T S]
    generalize m - a = n
    induction n with
    | zero => rfl
    | succ n ih => show app (w ++ _) _ = app w _; rw [← app_app, ih]

/-- The packets for all copies, 40 or 41 at the end. -/
def endOk (m c l : Nat) (as : List Nat) (b back : Nat) (p : List COp) (S : List Seg) : Bool :=
  exS p [.lit (flat m in1)] == some S && costS p == c && levS p == l && evP p == sc as b ++ (sc [1] 0 ++ .conv :: List.replicate back .w)

theorem end40_ok : endOk 40 145 1 (List.replicate 20 1 ++ [2]) 4 0 end40 fin40 = true := by decide +kernel
theorem end41_ok : endOk 41 109 0 (List.replicate 21 1 ++ [2]) 2 4 end41 fin41 = true := by decide +kernel

theorem end_trips {m c l b back : Nat} {as : List Nat} {p : List COp} {S : List Seg} (h : endOk m c l as b back p S = true) {M : Nat} {Y Y1 Y2 Z : Tape}
    (h1 : Resp as b Y Y1) (h2 : Take 1 Y1 Y2) (h3 : Conv (M + back) Y2 (rep (M + back) wL Z)) :
    ∃ f, Row l f ∧ Trips c (den m in1 Y) (f (den kMin S (rep M wL Z))) := by
  simp only [endOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨e1, rfl⟩, rfl⟩, e4⟩ := h
  rw [← flat_den]
  refine exS_cost (M := M + back) (Nat.le_refl _) p e1 (RS_of p ?_)
  rw [e4]
  refine (RE.append _).mpr ⟨Y1, RE_resp _ h1, (RE.append _).mpr ⟨Y2, RE_resp [1] (b := 0) (show Resp [1] 0 Y1 Y2 from ⟨Y2, h2, rfl⟩), _, h3, ?_⟩⟩
  rw [Nat.add_comm, rep_add]; exact RE_ws back _

/-- **The first gap, if it is long enough for all copies.**  k = 50 + 2 j copies stand on its left (`m` = 40), or 51 + 2 j (`m` = 41).  When they are used
up, the block behind them is turned into a stock of M words, behind the string `S`. -/
theorem first_stock {m c l b back : Nat} {as : List Nat} {p : List COp} {S : List Seg} (h : endOk m c l as b back p S = true) (hm : kMin ≤ m)
    {n j : Nat} {Y Y1 Y2 Y3 Z : Tape} {M : Nat} (hy : Trips (n + 2 + (12 + j)) Y Y1)
    (h1 : Resp as b Y1 Y2) (h2 : Take 1 Y2 Y3) (h3 : Conv (M + back) Y3 (rep (M + back) wL Z)) {T M' : Tape} (hT : Turns T M')
    (K : Nat) (ns : List Nat) (hK : 4 * (packets1 j + 4 ^ 7 * c) + 2 ≤ 6 * K) :
    ∃ s f, n + (packets1 j + 4 ^ 7 * c) ≤ s ∧ Row (7 + l) f ∧
      steps s ⟨app tailD (den (m + 10 + 2 * j) str1 Y), z1 (4 * n + 6) (app KR (app vR (rowE (K :: ns) T))), .D⟩ =
        some ⟨app tailD (f (den kMin S (rep M wL Z))), z1 (6 * K + 2 - 4 * (packets1 j + 4 ^ 7 * c)) (marksE ns M'), .D⟩ := by
  obtain ⟨X2, a1, a2⟩ := Trips.split hy
  obtain ⟨X1, a0, a1⟩ := Trips.split a1
  obtain ⟨f, r, t⟩ := first_trips (k := m + 10 + 2 * j) (by omega) a2
  rw [show m + 10 + 2 * j - 10 - 2 * j = m by omega] at t
  obtain ⟨f2, r2, t2⟩ := end_trips h h1 h2 h3
  obtain ⟨f3, r3, t3⟩ := r.trips t2
  have a := thru_trips thru1_ok (k := m + 10 + 2 * j) (by omega) n a0
  have b := thru_trips thru1_ok (k := m + 10 + 2 * j) (by omega) 2 a1
  obtain ⟨s, l, e⟩ := gap_any way_ok (by decide) a (resp_ones [1, 1] rfl b) hT K ns (Trips.add t t3) hK
  exact ⟨s, _, l, r3.comp r2, e⟩

/-! ## The second gap -/

theorem thru2_ok : thruOk thru2 str2 = true := by decide +kernel
theorem all2_ok : exS all2 (onK str2) = some fin2 := by decide +kernel
theorem cost2 : costS all2 = 2653 ∧ levS all2 = 3 := by decide +kernel
theorem ev2 : evP all2 = sc (List.replicate 7 1) 0 ++ (.many 3 :: (sc [2, 3] 2 ++ (sc [1] 0 ++ .conv :: List.replicate 5 .w))) := by decide +kernel

/-- The packets from the end of the way over the string to the stock, for every k. -/
theorem second_trips {k : Nat} (hk : kMin ≤ k) {m : Nat} {Y Y1 Y2 Y3 Z : Tape} (h1 : Trips (k + 4) Y Y1) (h2 : Resp [2, 3] 2 Y1 Y2)
    (h3 : Take 1 Y2 Y3) (h4 : Conv (m + 5) Y3 (rep (m + 5) wL Z)) :
    ∃ f, Row 3 f ∧ Trips 2653 (app wayK6.start (den k str2 Y)) (f (den k fin2 (rep m wL Z))) := by
  obtain ⟨c1, c2⟩ := cost2
  rw [onK2, ← c1, ← c2]
  have hk' : 40 ≤ k := hk
  rw [show k + 4 = 7 + (k - 3) by omega] at h1
  obtain ⟨X, a1, a2⟩ := Trips.split h1
  refine exS_cost (M := m + 5) hk all2 all2_ok (RS_of all2 ?_)
  rw [ev2]
  refine (RE.append _).mpr ⟨X, RE_ones a1, Y1, a2, (RE.append _).mpr ⟨Y2, RE_resp _ h2, (RE.append _).mpr ⟨Y3, RE_resp [1] (b := 0) (show Resp [1] 0 Y2 Y3 from ⟨Y3, h3, rfl⟩), _, h4, ?_⟩⟩⟩
  rw [Nat.add_comm, rep_add]; exact RE_ws 5 _

/-- **The second gap.**  Left of the gap stand `str2` with k copies and a tape Y.  After the string K every copy sends a packet to Y, and 2653 packets later the
block has been turned into a stock of m words.  In front of the stock stand k - 4 copies of another word (`fin2`). -/
theorem second_gap {n k : Nat} (hk : kMin ≤ k) {m : Nat} {Y Y1 Y2 Y3 Z : Tape} (h1 : Trips (n + 2 + (k + 4)) Y Y1) (h2 : Resp [2, 3] 2 Y1 Y2)
    (h3 : Take 1 Y2 Y3) (h4 : Conv (m + 5) Y3 (rep (m + 5) wL Z)) {T M : Tape} (hT : Turns T M) (K : Nat) (ns : List Nat) (hK : 4 * 2653 + 2 ≤ 6 * K) :
    ∃ s f, n + 2653 ≤ s ∧ Row 3 f ∧
      steps s ⟨app tailD (den k str2 Y), z1 (4 * n + 6) (app KR (app vR (rowE (K :: ns) T))), .D⟩ =
        some ⟨app tailD (f (den k fin2 (rep m wL Z))), z1 (6 * K + 2 - 4 * 2653) (marksE ns M), .D⟩ := by
  obtain ⟨X2, a1, a2⟩ := Trips.split h1
  obtain ⟨X1, a0, a1⟩ := Trips.split a1
  obtain ⟨f, r, t⟩ := second_trips hk a2 h2 h3 h4
  have a := thru_trips thru2_ok hk n a0
  have b := thru_trips thru2_ok hk 2 a1
  obtain ⟨s, l, e⟩ := gap_any way_ok (by decide) a (resp_ones [1, 1] rfl b) hT K ns t hK
  exact ⟨s, f, l, r, e⟩

theorem post2_ok : exS post2 fin2 = some (shift 18 in2) := by decide +kernel
theorem loop2_ok : exS loop2 in2 = some (shift 14 in2) := by decide +kernel
theorem cost3 : costS post2 = 228803 ∧ levS post2 = 8 ∧ costS loop2 = 499791 ∧ levS loop2 = 7 := by decide +kernel
theorem ev3 : evP post2 = sc (List.replicate 0 1) 0 ∧ evP loop2 = sc (List.replicate 0 1) 0 := by decide +kernel

/-- **The copies in front of the stock are used up like a stock.**  A round takes 14 of them and makes 7 levels, and nothing behind them changes, whatever it is. -/
theorem second_rounds {k j : Nat} (hk : kMin + 18 + 14 * j ≤ k) (Y : Tape) :
    ∃ f, Row (8 + 7 * j) f ∧ Trips (228803 + 4 ^ 8 * loopCost 499791 7 j) (den k fin2 Y) (f (den (k - 18 - 14 * j) in2 Y)) := by
  obtain ⟨c1, c2, c3, c4⟩ := cost3
  obtain ⟨f1, r1, t1⟩ := exS_ones post2_ok ev3.1 (k := k) (by omega) (Y := Y) rfl
  obtain ⟨f2, r2, t2⟩ := loop_iter loop2_ok ev3.2 j (k := k - 18) (by omega) (Y := Y) (by rw [Nat.zero_mul]; rfl)
  rw [c1, den_shift] at t1
  rw [c2] at r1
  rw [c3, c4] at t2
  rw [c4] at r2
  obtain ⟨f3, r3, t3⟩ := r1.trips t2
  exact ⟨_, r3.comp r2, Trips.add t1 t3⟩

/-- j rounds need more than 4^(7 j) packets. -/
theorem second_long (j : Nat) : 4 ^ (7 * j) ≤ loopCost 499791 7 j + 1 := by
  induction j with
  | zero => simp [loopCost]
  | succ j ih =>
    rw [loopCost, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have := Nat.mul_le_mul_left (4 ^ 7) ih
    omega

/-! ## Over a counter -/

/-- What a counter gives the second gap: the packets, the words, the conversion to m + 5 words, and the end of the block. -/
def conv2 (m : Nat) (as : List Nat) (b : Nat) (l : List It) : Option (List Bool × List It) :=
  (respN [2, 3] 2 l).bind fun l1 => (takeN 1 l1).bind fun l2 => (convN (m + 5) l2).bind fun l3 =>
    (runS b as (litOf l3).1 Z12 .D).bind fun e => (respN as b (litOf l3).2).map fun l4 => (e, l4)

/-- **The second gap over a counter.** -/
theorem second_gap_counter {n k : Nat} (hk : kMin ≤ k) {Y L : Tape} {l l' : List It} (h1 : Trips (n + 2 + (k + 4)) Y (encN l L)) {m : Nat} {as : List Nat} {b : Nat}
    {e : List Bool} (h : conv2 m as b l = some (e, l')) {T M : Tape} (hT : Turns T M) (K : Nat) (ns : List Nat) (hK : 4 * 2653 + 2 ≤ 6 * K) :
    ∃ s f, n + 2653 ≤ s ∧ Row 3 f ∧
      steps s ⟨app tailD (den k str2 Y), z1 (4 * n + 6) (app KR (app vR (rowE (K :: ns) T))), .D⟩ =
        some ⟨app tailD (f (den k fin2 (rep m wL (app e (encN l' L))))), z1 (6 * K + 2 - 4 * 2653) (marksE ns M), .D⟩ := by
  unfold conv2 at h
  obtain ⟨l1, a1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l2, a2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l3, a3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, a4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l4, a5, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have c := convN_sound a3 L
  rw [litOf_sound l3 L] at c
  exact second_gap hk h1 (respN_sound a1 L) (takeN_sound a2 L) ⟨_, _, _, _, _, _, c, a4, respN_sound a5 L, rfl⟩ hT K ns hK

/-- **The number of words**: with N words and digit d behind the copies after the k + 4 packets, 3 m + 22 + t = 2 N + d mod 2, where t < 6 when the conversion stops with fewer than 3
words left. -/
theorem second_words {m : Nat} {as : List Nat} {b d N : Nat} {r l' : List It} {e : List Bool} (hd : d < 4)
    (h : conv2 m as b (It.lev d N :: r) = some (e, l')) : ∃ t, 3 * m + 22 + t = 2 * N + d % 2 := by
  unfold conv2 at h
  obtain ⟨l1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l3, h3, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t1, p1, q1⟩ := two_resp _ h1 (t := 2 * N + d % 2) (by simp [two, hd])
  obtain ⟨t2, p2, q2⟩ := two_take h2 p1
  obtain ⟨t3, p3, q3⟩ := two_conv _ h3 p2
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at q1
  exact ⟨t3, by omega⟩

end H60438

#print axioms H60438.first_gap
#print axioms H60438.first_stock
#print axioms H60438.end40_ok
#print axioms H60438.end41_ok
#print axioms H60438.second_gap_counter
#print axioms H60438.second_rounds
#print axioms H60438.second_words
