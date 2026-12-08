"""Run accel.py and record the digit shapes at every plain sweep that is an overflow (end cells 11 -> 1).

    python3 py/ovfwatch.py A|B SECONDS [START_STEPS]

At an overflow every wall should be W3 (a run 4, mirrored), so that lean/Cycle.lean's list map is defined there.
"""
import collections
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('accel', os.path.join(HERE, 'accel.py'))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
sys.setrecursionlimit(10000)
which, secs = sys.argv[1], float(sys.argv[2])
start = int(float(sys.argv[3])) if len(sys.argv) > 3 else 1000000
A.use(which)
orig = A.SPEC.sweep
log = collections.Counter()


def sweep(state, carry=('S3',)):
    r = orig(state, carry=carry)
    if r[0] == 'ok' and r[1][3] != state[3]:
        log[(state[3], r[1][3], tuple(sorted(set(sh for sh, k in state[1]))))] += 1
    return r


A.SPEC.sweep = sweep
A.run(start, secs, None)
for k, v in sorted(log.items(), key=lambda kv: -kv[1]):
    print('END-CHANGE', v, k)
