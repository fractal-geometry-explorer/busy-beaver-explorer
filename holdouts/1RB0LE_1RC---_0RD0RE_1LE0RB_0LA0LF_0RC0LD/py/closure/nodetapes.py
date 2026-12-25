"""Write the nodes of a trace of c/deep.cpp (-t) as "STEP TAPE" lines, for the direct run c/blank.c.
usage: python3 nodetapes.py CERT.json.gz TRACE MAXSTEP
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pqmap import load  # noqa: E402
from stepcost import tape  # noqa: E402

L, _ = load(sys.argv[1])
with open(sys.argv[2]) as f:
    for ln in f:
        a = [int(x) for x in ln.split()]
        if a[0] > float(sys.argv[3]):
            break
        print(a[0], tape(L[a[1]][0], a[2:]))
