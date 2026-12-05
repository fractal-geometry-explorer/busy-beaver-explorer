"""Comparison for xreturn.py: the FIBv7 machine 1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD from 0^inf <A 1^a 0^inf
(a odd) to the next configuration of that form, by direct simulation (../1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/c/from.c).

usage: python3 holdouts/fib-recipe-check/fibreturn.py      prints a, ('S', a', events, steps)
"""
import os, re, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---", "c", "from.c")
EXE = "/tmp/bb_fib_from"
subprocess.run(["gcc", "-O2", "-o", EXE, SRC], check=True)
M = "1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD"
for a in range(1, 80, 2):
    p = subprocess.Popen([EXE, M, "A0" + "1" * a, "2000000000", "A", "L", "100000000"], stdout=subprocess.PIPE, text=True)
    k, res = 0, None
    for line in p.stdout:
        x, b = line.split()
        if x in ("halted", "running", "tape"):
            res = (x, b, k)
            break
        k += 1
        if k > 1 and re.fullmatch(r"A01+", b):
            res = ("S", len(b) - 2, k - 1, int(x))
            break
    p.kill()
    print(a, res, flush=True)
