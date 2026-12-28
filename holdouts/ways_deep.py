"""Write a long proved run in blocks of cells for one machine: lean/BlockWays.lean, lean/WaysLong.lean and lean/check_ways.sh.

The bound is `no_halt_ways`: no halt in the first 10^E steps, by the run of `tools/lean/TM/Ways.lean` in blocks of K cells, which finds its loops,
checks each once for all counts and remembers it.  `tools/lean/sweep/ways_sweep.sh` shows how far a machine gets for each K.  The bound is a theorem only
once the machine's `lean/check_ways.sh` passes.

usage: python3 holdouts/ways_deep.py MACHINE K E MINUTES
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

RUN = """import Machine
import TM.WaysRun

/-!
# The run in blocks of {k} cells, as a compiled definition

Written by `holdouts/ways_deep.py`; evaluated in `WaysLong.lean`.
-/

namespace {ns}

open TM TM.Ways

def dec : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F
def enc : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The table of the machine on numbers. -/
def tab : Tab := fun q a => match trans (dec q) a with
  | none => none
  | some (w, .R, s) => some (w, true, enc s)
  | some (w, .L, s) => some (w, false, enc s)

theorem codes : Codes tab dec trans := by
  intro q a w d q' h
  have e : ∀ s, dec (enc s) = s := by intro s; cases s <;> rfl
  unfold tab at h
  split at h <;> cases h <;> simp_all

/-- The length to reach. -/
def waysN : Nat := 10 ^ {e}

def waysRun : Bool := reaches tab {k} waysN

end {ns}
"""

LONG = """import BlockWays

/-!
# {m}: no halt in the first 10^{e} steps

The run in blocks of {k} cells of `tools/lean/TM/Ways.lean`, evaluated by `native_decide` with compiled code loaded: `check_ways.sh`.
Written by `holdouts/ways_deep.py`.
-/

namespace {ns}

open TM TM.Ways

/-- **No halt in the first 10^{e} steps from blank tape.** -/
theorem no_halt_ways : ∃ c, steps waysN init = some c := no_halt codes (by decide) (by native_decide : waysRun = true)

end {ns}
"""

SH = """#!/bin/bash
# The long run in blocks (WaysLong.lean, 10^{e} steps), with compiled code loaded for native_decide (tools/lean/check_native.sh).
# About {t}.  Written by holdouts/ways_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean BlockWays.lean" WaysLong.lean
"""


def main(m, k, e, t):
    d = os.path.join(HERE, m, "lean")
    ns = re.search(r"^namespace (\S+)", open(os.path.join(d, "Machine.lean")).read(), re.M).group(1)
    for name, text in (("BlockWays.lean", RUN), ("WaysLong.lean", LONG), ("check_ways.sh", SH)):
        for a, b in (("{ns}", ns), ("{m}", m), ("{k}", k), ("{e}", e), ("{t}", t)):
            text = text.replace(a, b)
        with open(os.path.join(d, name), "w") as f:
            f.write(text)
    os.chmod(os.path.join(d, "check_ways.sh"), 0o755)


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    main(*sys.argv[1:])
