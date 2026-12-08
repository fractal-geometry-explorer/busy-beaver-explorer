"""Check that the G07 map copied into 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean (namespace
H141594.G07) is textually the map of the G07 reductions (Wave.lean of 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF and
of its twin 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF).  Exit 1 if not."""
import os, re, sys
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'holdouts')
def defs(path):
    s = open(os.path.join(H, path)).read()
    out = {}
    for name in ('waveL', 'wave', 'next', 'iter'):
        m = re.search(r'^def ' + name + r'\b.*?(?=^\S|\Z)', s, re.M | re.S)
        out[name] = m.group(0).strip() if m else None
    return out
ref = defs('1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean')
bad = 0
for f in ('1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/lean/Wave.lean', '1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF/lean/Wave.lean'):
    d = defs(f)
    for k, v in ref.items():
        same = v is not None and d[k] == v
        bad += not same
        print(('same     ' if same else 'DIFFERENT'), k, f)
sys.exit(1 if bad else 0)
