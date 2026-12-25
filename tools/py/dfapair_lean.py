#!/usr/bin/env python3
"""Write a Lean proof of non-halting from two automata (soundness: tools/lean/TM/DfaPair.lean).

usage: dfapair_lean.py OUTDIR NAMESPACE LEFT.txt RIGHT.txt [START_STATE [STEPS]]

LEFT.txt and RIGHT.txt hold one line per automaton state, "next-on-0 next-on-1", both sides read from the blank far end
toward the head; state 0 is the blank tape and must go to itself on 0. OUTDIR already has Machine.lean (states A to F, table `trans`, as
written by tools/py/bbtools/leangen.py). Writes OUTDIR/DfaCert.lean (the automata and the test, to be compiled) and
OUTDIR/DfaProof.lean (the theorem). START_STATE defaults to A, STEPS (the run starts in the set after that many) to 0.
The set of abstract configurations is computed by Lean, so it is not part of the input. Check with

  LEAN=.../bin/lean tools/lean/check_native.sh OUTDIR "Machine.lean DfaCert.lean" DfaProof.lean
"""
import os
import sys


def table(path):
    rows = [tuple(map(int, line.split())) for line in open(path) if line.strip()]
    assert all(len(r) == 2 and 0 <= min(r) and max(r) < len(rows) for r in rows), path + ": bad row"
    assert rows[0][0] == 0, path + ": state 0 must stay on blank"
    return len(rows), " ".join(f"{a} {b}" for a, b in rows)


def main(out, ns, left, right, start="A", steps="0"):
    (nl, tl), (nr, tr) = table(left), table(right)
    states = "ABCDEF"
    cert = f"""import Machine
import TM.DfaPair

/-! Two automata ({nl} states for the left half tape, {nr} for the right one) and the test of the set they give.
Written by `tools/py/dfapair_lean.py`; the theorem is in `DfaProof.lean`. -/

namespace {ns}

open TM TM.DfaPair

def num : St → Nat
{chr(10).join(f"  | .{s} => {i}" for i, s in enumerate(states))}

def stOf : Nat → St
{chr(10).join(f"  | {i} => .{s}" for i, s in enumerate(states[:-1]))}
  | _ => .F

def leftAuto : Dfa := Dfa.ofString "{tl}"

def rightAuto : Dfa := Dfa.ofString "{tr}"

def dfaCert : Bool := run trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num stOf .{start} {steps}

end {ns}
"""
    proof = f"""import DfaCert

/-! The machine never halts from blank tape in state {start}: a closed set given by two automata, computed and checked
by compiled evaluation (`native_decide`). -/

namespace {ns}

open TM TM.DfaPair

theorem never_halts : ¬ Halts trans (blankCfg .{start}) :=
  run_not_halts (by intro s; cases s <;> simp) (show dfaCert = true by native_decide)

#print axioms never_halts

end {ns}
"""
    for name, text in (("DfaCert.lean", cert), ("DfaProof.lean", proof)):
        with open(os.path.join(out, name), "w") as f:
            f.write(text)


if __name__ == "__main__":
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    main(*sys.argv[1:])
