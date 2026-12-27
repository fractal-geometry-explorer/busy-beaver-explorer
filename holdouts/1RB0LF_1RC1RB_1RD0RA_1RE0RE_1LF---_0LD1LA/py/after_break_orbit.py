#!/usr/bin/env python3
"""Compare the near-end orbit, run from the machine's own start through the partner's halt, with the exact run after it.

    g++ -O2 -fopenmp -o nearend ../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/c/nearend.cpp
    python3 py/after_break_orbit.py ./nearend [Kmax far parts epochs seed]

The orbit starts from the first list state of start E (step 48 of the partner) and knows nothing of the exact run after
the break.  Every recorded event of data/after-break-events.txt must follow the orbit's first failure, in order, with
the same kind and the same 16 nearest letters.  The first one (list step 1) falls inside the stretch where the orbit runs
the plain table until no far part is left, so it is not compared.
"""
import os
import re
import subprocess
import sys

MACHINE = "1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA"
here = os.path.dirname(os.path.abspath(__file__))
exe = sys.argv[1]
kmax, far, parts, epochs, seed = sys.argv[2:7] + ["1500", "900", "4", "130", "2"][len(sys.argv[2:7]):]
env = dict(os.environ, START="E", TABLE=MACHINE, TURN="A", HF="40000")
out = subprocess.run([exe, "orbit", epochs, kmax, far, parts, seed], capture_output=True, text=True, env=env).stdout.splitlines()

events = None
for line in out:
    m = re.match(r"epoch \d+: (back: )?E reads the last 1, (during a crossing|no crossing), near (\d+)", line)
    if m and m[1] and events is None:
        events = []
    if m and events is not None:
        events.append((m[2], m[3]))
recorded = []
for line in open(os.path.join(here, "..", "data", "after-break-events.txt")):
    m = re.match(r"(\d+) (during a crossing|no crossing) (\d+)", line)
    if m and int(m[1]) > 1:
        recorded.append((int(m[1]), m[2], m[3]))
good = sum(events is not None and i < len(events) and events[i] == r[1:] for i, r in enumerate(recorded))
print(f"{good} of {len(recorded)} recorded events after the break agree")
for line in out:
    if "for every far part" in line or "REPEAT" in line or "DISAGREE" in line or "not determined" in line or "epochs of" in line:
        print(line)
sys.exit(good != len(recorded))
