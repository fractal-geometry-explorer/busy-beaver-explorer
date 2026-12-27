#!/usr/bin/env python3
"""Write lean/CalmRun.lean: the run of the engine for the stopped table (lean/CalmMachine.lean) from blank tape in state
B, cut into pieces that Lean's kernel can evaluate one at a time.

Run lean/check.sh first (it makes the .olean files).  usage: calmrun.py [PIECES [MOVES]]     (default 10 pieces of 2000)
Each piece takes 10 to 30 s to check; from about 30,000 moves on a piece needs more than 6 GB.
"""
import os
import re
import subprocess
import sys
import tempfile
import textwrap

LEAN_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean")
LIB = os.path.join(LEAN_DIR, "..", "..", "..", "tools", "lean", "out")

DUMP = """import CalmPair
open Calm Calm.Far
def cells (w : List Bool) : String := "[" ++ String.intercalate ", " (w.map fun x => if x then "true" else "false") ++ "]"
def item : Item → String
  | .bits w => s!".bits {cells w}"
  | .run kd n k => s!".run .{((repr kd).pretty.splitOn ".").getLast!} {n} {k}"
def items (xs : List Item) : String := "[" ++ String.intercalate ", " (xs.map item) ++ "]"
def go : Nat → Node → IO Unit
  | 0, _ => pure ()
  | c + 1, x => match Calm.run MOVES x with
    | none => throw (IO.userError "the table halts")
    | some y => do
      IO.println s!"{items y.L}\\n{items y.R}\\n{((repr y.q).pretty.splitOn ".").getLast!} {(deep y.L).log2}"
      go c y
#eval go PIECES (start .B)
"""

HEAD = """import CalmPair

/-!
# No halt in the first 2^{e} and 2^{f} steps, evaluated in Lean's kernel

Written by `py/calmrun.py`.  The run of the engine for the stopped table from blank tape in state B, {total:,} moves in {p}
pieces of {m:,} moves each, every piece evaluated by the kernel (`decide +kernel`, 10 to 30 s a piece, no compiled code
in the proof).  `CalmLong.lean` goes
much further with compiled code and the faster engine.
-/

namespace CalmRun

open TM Calm Calm.Far

set_option maxRecDepth 100000
"""

TAIL = """theorem deep{p} : 2 ^ {e} ≤ deep n{p}.L := by
  apply of_decide_eq_true
  decide +kernel

/-- **No halt of `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` in the first 2^{e} steps from blank tape.** -/
theorem first_lasts (t : Nat) (h : t ≤ 2 ^ {e}) : ∃ c, TM.steps StepPairs.PairJ.transY t (blankCfg .A) = some c :=
  (CalmPair.pairJ (long_of_reach reached deep{p})).1 t h

/-- **No halt of `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` in the first 2^{f} steps from blank tape.** -/
theorem second_lasts (t : Nat) (h : t ≤ 2 ^ {f}) : ∃ c, TM.steps StepPairs.PairJ.transX t (blankCfg .A) = some c :=
  (CalmPair.pairJ (long_of_reach reached deep{p})).2 t (by omega)

end CalmRun

#print axioms CalmRun.first_lasts
#print axioms CalmRun.second_lasts
"""


def short(match):
    """A list of cells, with long stretches of ones or of `1 0` written as `lrep`."""
    w = match.group(1).split(", ")
    if len(w) < 30:
        return match.group(0)
    out, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        k = i
        while w[k:k + 2] == ["true", "false"]:
            k += 2
        if j - i >= 8:
            out.append(("rep", f"lrep {j - i} [{w[i]}]"))
            i = j
        elif k - i >= 12:
            out.append(("rep", f"lrep {(k - i) // 2} [true, false]"))
            i = k
        else:
            if out and out[-1][0] == "cells":
                out[-1][1].append(w[i])
            else:
                out.append(("cells", [w[i]]))
            i += 1
    return ".bits (" + " ++ ".join(x if kind == "rep" else "[" + ", ".join(x) + "]" for kind, x in out) + ")"


def lean(text):
    exe = subprocess.run("readlink -f $(command -v lean)", shell=True, capture_output=True, text=True).stdout.strip()
    core = os.path.join(os.path.dirname(exe), "..", "lib", "lean")
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Dump.lean")
        open(path, "w").write(text)
        env = dict(os.environ, LEAN_PATH=":".join([core, LIB, os.path.join(LEAN_DIR, "out")]))
        return subprocess.run([exe, path], capture_output=True, text=True, check=True, env=env).stdout.split("\n")


def main():
    pieces = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    moves = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    lines = lean(DUMP.replace("MOVES", str(moves)).replace("PIECES", str(pieces)))
    e = int(lines[3 * pieces - 1].split()[1])
    out = [HEAD.format(e=e, f=e - 2, p=pieces, m=moves, total=pieces * moves)]
    for i in range(1, pieces + 1):
        left, right, state = lines[3 * i - 3:3 * i]
        left, right = (re.sub(r"\.bits \[([^\]]*)\]", short, x) for x in (left, right))
        body = ["⟨" + left + ",", right + f", .{state.split()[0]}⟩"]
        fill = [textwrap.fill(x, 116, initial_indent="  ", subsequent_indent="    ", break_long_words=False) for x in body]
        out.append(f"def n{i} : Node :=\n" + "\n".join(fill) + "\n")
        before = "(start .B)" if i == 1 else f"n{i - 1}"
        out.append(f"theorem p{i} : piece {moves} {before} n{i} = true := by decide +kernel\n")
    out.append(f"theorem reached : ∃ T, TM.steps Calm.trans T (blankCfg .B) = some n{pieces}.cfg :=")
    out += [f"  reach_piece p{i} <|" for i in range(pieces, 1, -1)]
    out.append("  reach_piece p1 <| ⟨0, by rw [cfg_start]; rfl⟩\n")
    out.append(TAIL.format(p=pieces, e=e, f=e - 2))
    open(os.path.join(LEAN_DIR, "CalmRun.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    main()
