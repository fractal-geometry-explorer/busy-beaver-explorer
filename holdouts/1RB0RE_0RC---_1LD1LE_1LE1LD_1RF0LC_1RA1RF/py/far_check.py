"""Check lean/LongRun.lean (no halt in the first 10^12 steps) of this machine and of the seven other holdouts that run
its list program; with `long` also lean/LongRun15.lean (10^15 steps, 15 to 25 minutes each).

The fast engine for the list program is lean/Shift, Turns, Swp, JumpT, FoldT, JumpX and Far.lean of this folder.  The
other machines' folders hold the list program (End.lean) for their own table, copied by their own scripts; here the
engine files are copied next to it the same way (only the imports and the namespace change), in lean/out/far of the
machine's folder, which git ignores.  So the engine is in the repository once.

usage: python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py [MACHINE ...] [long]
       (all eight without a name; LEAN, LEANLIB as for tools/lean/check.sh)
"""
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.join(HERE, "..", "..")
MAIN = "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF"
ENGINE = ["Shift", "Turns", "Swp", "JumpT", "FoldT", "JumpX", "Far"]
# machine: (folder of the list program inside lean/, its namespace)
WHERE = {
    MAIN: ("", "H75625"),
    "1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---": ("P75625", "H75625"),
    "1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB": ("P75625", "H75625"),
    "1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF": ("watch", "H75625W"),
    "1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD": ("P121862/watch", "H75625W"),
    "1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD": ("P121862/watch", "H75625W"),
    "1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE": ("P121862/watch", "H75625W"),
    "1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA": ("P58953/watch", "H58953W"),
}


def deps(lean, f, seen):
    """The files of the folder that f needs, in order, f last."""
    if f in seen:
        return
    with open(os.path.join(lean, f)) as h:
        for m in re.findall(r"^import (\S+)$", h.read(), flags=re.M):
            g = m.replace(".", "/") + ".lean"
            if os.path.exists(os.path.join(lean, g)):
                deps(lean, g, seen)
    seen.append(f)


def check(machine, long):
    src = os.path.join(HOLD, machine, "lean")
    dst = os.path.join(src, "out", "far")
    sub, ns = WHERE[machine]
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if d != "out"]
        to = os.path.join(dst, os.path.relpath(root, src))
        os.makedirs(to, exist_ok=True)
        for f in files:
            if f.endswith(".lean"):
                shutil.copy(os.path.join(root, f), to)
    if sub:
        for name in ENGINE:
            with open(os.path.join(HOLD, MAIN, "lean", name + ".lean")) as f:
                text = f.read()
            pre = sub.replace("/", ".") + "."
            text = re.sub(r"^import (\w+)$", lambda m: "import " + pre + m.group(1), text, flags=re.M)
            text = re.sub(r"\bH75625\b", ns, text)
            with open(os.path.join(dst, sub, name + ".lean"), "w") as f:
                f.write(text)
    files = []
    deps(dst, "LongRun15.lean" if long else "LongRun.lean", files)
    print("==== " + machine, flush=True)
    subprocess.run([os.path.join(HOLD, "..", "tools", "lean", "check.sh"), dst] + files, check=True)


args = [a for a in sys.argv[1:] if a != "long"]
for a in args:
    if a not in WHERE:
        sys.exit("unknown machine " + a)
for m in args or WHERE:
    check(m, "long" in sys.argv[1:])
