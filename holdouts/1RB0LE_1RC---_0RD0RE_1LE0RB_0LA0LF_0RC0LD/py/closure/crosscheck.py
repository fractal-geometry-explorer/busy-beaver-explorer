"""The nodes of c/deep.cpp against the older accelerated simulator (pclosure.real_nodes), which knows nothing of the
certificate.  That simulator jumps repeated cycles, so it shows a part of the nodes: up to the end of TRACE every one of
them must be a node of TRACE, at the same step.  Tapes are compared by their length and by their value as a binary
number modulo the prime 2^127 - 1.  For the mirror machine set the environment variables of its README.
usage: python3 crosscheck.py CERT.json.gz TRACE SECONDS FIRST_STEP     (TRACE from deep -t, whose steps start at 0 or at
       the first node's step; FIRST_STEP is added to them)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pclosure  # noqa: E402
from pqmap import load  # noqa: E402

P = 2 ** 127 - 1


def value(text, counts):
    it, v, n = iter(counts), 0, 0
    for p in text.split():
        w, k = (p[1:p.index(')')], next(it)) if p[0] == '(' else (p, 1)
        bits = sum(1 << i for i, ch in enumerate(w) if ch == '1')
        q = pow(2, len(w), P)
        v = (v + bits * pow(2, n, P) * (pow(q, k, P) - 1) * pow(q - 1, -1, P)) % P
        n += len(w) * k
    return v, n


def main(cert, trace, sec, first):
    L, _ = load(cert)
    pclosure.accel.TRACK_STEPS = True
    old = [(int(str(st)), t, [int(str(c)) for c in cs]) for st, t, cs in pclosure.real_nodes(sec)]
    at = {st: (t, cs) for st, t, cs in old}
    n = 0; last = -1; start = None; bad = 0
    for ln in open(trace):
        a = ln.split(); st = int(a[0]) + first
        start = st if start is None else start
        if st in at:
            n += 1
            bad += value(*at[st]) != value(L[int(a[1])][0], [int(x) for x in a[2:]])
        last = st
    due = sum(start <= st <= last for st in at)
    print('%d nodes of the older simulator up to step 10^%d: %d at the same step in the trace, %d of these with another tape'
          % (due, len(str(min(last, max(at)))) - 1, n, bad))
    return bad > 0 or n < due or not n


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])))
