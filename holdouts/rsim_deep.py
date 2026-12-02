"""Write the deep checked-simulator bound of a machine: lean/RSimRun.lean, lean/RSimLong.lean and lean/check_big.sh.

The bound is `rsim_long : ∃ c, TM.steps trans longN (TM.blankCfg .A) = some c` with longN = 10^E, by `run_ok` of the
checked accelerated simulator `tools/lean/TM/RSim.lean` (every move proved, every jump checked by a symbolic period),
evaluated by `native_decide` with compiled code loaded (`tools/lean/check_native.sh`).  Pick E from a sweep
(`tools/lean/sweep/rsim_sweep.sh`), then run the machine's `lean/check_big.sh`: the bound is a theorem only once that
check passes.

usage: python3 holdouts/rsim_deep.py MACHINE E [--force]
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

RUN = """import Machine
import TM.RSim

/-!
# The long run of the checked accelerated simulator, as a compiled definition

Compiled with the machine (`check_big.sh`), so that `RSimLong.lean` evaluates it with specialized native code.
Written by `holdouts/rsim_deep.py`.
-/

namespace {ns}

open TM TM.RS

deriving instance Hashable for St

/-- The target of the long run. -/
def longN : Nat := 10 ^ {e}

/-- The steps the checked simulator accounts for, run towards `longN` from blank tape. -/
def longRun : Nat := (runTo trans longN 1000000000000000 (TM.RS.init trans .A)).n

end {ns}
"""

LONG = """import RSimRun

/-!
# {m}: no halt in the first 10^{e} steps

By the checked accelerated simulator of `TM/RSim.lean` (every move proved, every jump checked by running one period
symbolically), evaluated by `native_decide` with compiled code loaded: `check_big.sh`.  Written by
`holdouts/rsim_deep.py`.
-/

namespace {ns}

open TM TM.RS

theorem rsim_long : ∃ c, TM.steps trans longN (TM.blankCfg .A) = some c :=
  run_ok trans .A longN 1000000000000000 (by native_decide : longN ≤ longRun)

end {ns}
"""

BIG = """#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^{e} steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
"""


def write(m, e, force=False):
    d = os.path.join(HERE, m, "lean")
    src = open(os.path.join(d, "Machine.lean")).read()
    ns = re.search(r"^namespace (\S+)", src, re.M).group(1)
    files = {"RSimRun.lean": RUN, "RSimLong.lean": LONG, "check_big.sh": BIG}
    for f in files:
        p = os.path.join(d, f)
        if os.path.exists(p) and not force and "rsim_deep.py" not in open(p).read():
            raise SystemExit(f"{p} exists and was not written by rsim_deep.py (use --force)")
    for f, t in files.items():
        p = os.path.join(d, f)
        with open(p, "w") as fh:
            fh.write(t.format(ns=ns, e=e, m=m))
        if f.endswith(".sh"):
            os.chmod(p, 0o755)
    return d


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    print(write(sys.argv[1], int(sys.argv[2]), "--force" in sys.argv))
