"""The copy-bit stream of 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD from the real run: one character per sweep
(D-turn to D-turn), 1 if the sweep reaches the left zone in copy mode, 0 in cycle mode, ? where the zone
explorer has no split (the first three sweeps).  Uses that machine's py/zone.py.

    python3 tools/py/autoseq/examples/copybits.py 1e9 > bits.txt     (about 3.5 minutes, 8,599 sweeps)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "..", "holdouts",
                                "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", "py"))
import zone  # noqa: E402

tr = zone.table(zone.MAIN)
rows = zone.real_dturns(tr, int(float(sys.argv[1])))
bits = []
for a, b in zip(rows, rows[1:]):
    a, b = zone.split(a), zone.split(b)
    if len(a) < 2 or len(b) < 2:
        bits.append("?")
        continue
    r0, r1 = zone.step(tr, a[0], a[1], 0), zone.step(tr, a[0], a[1], 1)
    assert (b == r0) != (b == r1), "sweep not explained by exactly one input bit"
    bits.append("1" if b == r1 else "0")
print("".join(bits))
