"""Which counter values lose the race?  Exhaustive test over all anomaly configurations of one word size.

For a machine of the family, a word size B and each of the two anomaly shapes (the one-block word [2B+2], and the
word [2B, 1]), start the accelerated simulator (hyb.py) from the Q configuration with that word and every counter
(k units, value 2^(k-1)+q, all gaps aligned; k = 1..B, q = 0..2^(k-1)-1), run it through NANOM anomalies and print
the counter values whose run halts (or does not come back to a regular Q configuration).

usage: python3 cascade_epochs.py MACHINE BMIN BMAX [NANOM=8]
output, one line per (B, shape):  B shape number-of-failures [(k, q, binary of the counter value), ...] [other]

Found (see the README of 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---): the counter value 2^(B-1) at the word [2B+2]
always halts (the configuration `bad` of lean/Cascade.lean there), and so do one to three other values per B, each
of which reaches such a configuration at a later anomaly.  The rest of the space (every other counter value) survives.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hyb import Nphi, jcoll, jump, transient


def run(m, W, k, q, nanom, maxev=6000):
    st = (list(W), k, q, None, [], 0)
    na = 0
    for _ in range(maxev):
        W, k, q, g, rest, n = st
        Ja = Nphi(W) // 2
        Jc = jcoll(k, q, g)
        J = Ja if Jc is None else min(Ja, Jc)
        if J == Ja:
            na += 1
            if na > nanom:
                return 'ok'
        st = jump(st, J)
        r = transient(m, st, 10**9)
        if r[0] != 'OK':
            return r[0]
        st = r[1]
    return 'long'


def main():
    m = sys.argv[1]
    bmin, bmax = int(sys.argv[2]), int(sys.argv[3])
    nanom = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    for B in range(bmin, bmax + 1):
        for shape in ('1', 'x1'):
            W = [2 * B + 2] if shape == '1' else [2 * B, 1]
            bad = []
            for k in range(1, B + 1):
                for q in range(0, 1 << (k - 1)):
                    r = run(m, W, k, q, nanom)
                    if r != 'ok':
                        bad.append((k, q, r))
            print(B, shape, len(bad), [(k, q, bin((1 << (k - 1)) + q)) for k, q, r in bad if r == 'HALT'],
                  [b for b in bad if b[2] != 'HALT'], flush=True)


if __name__ == '__main__':
    main()
