"""Number of runs on the tape over a long run (rleaccel, blocks of 2 cells), printed each time the step count passes
another factor of 30.  A FIBv7-style proof needs the tape to come back to a family with a bounded number of runs.

usage: python3 holdouts/fib-recipe-check/runcount.py MACHINE SECONDS
"""
import os, sys, time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools", "py", "bbtools"))
import rleaccel as R  # noqa: E402

s = R.Sim(sys.argv[1], 2)
t0, nxt = time.time(), 1e6
while time.time() - t0 < float(sys.argv[2]) and not s.halted:
    s.run(s.nmacro + 5000)
    if s.steps > nxt:
        L, Rr = s.stacks()
        print("steps %.2e runs %d" % (s.steps, len(L) + len(Rr) - 2), flush=True)
        while nxt < s.steps:
            nxt *= 30
