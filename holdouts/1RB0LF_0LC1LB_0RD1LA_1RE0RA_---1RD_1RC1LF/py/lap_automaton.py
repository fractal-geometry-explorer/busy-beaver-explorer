"""One lap of 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF (LAP_COUNTER.md section 2) as a 3-state invertible transducer.

Read the bits from the right end. The lap V' = not Inc(V) is the transducer with states f (start), g and k:

    f: flip the bit; next state g after a 0, f after a 1
    g: keep the bit; next state f after a 0, k after a 1
    k: flip the bit; stay in k

The carry stays inside the window exactly when the transducer is in state k at the left end of the window.

    python3 py/lap_automaton.py [LMAX]    compares the transducer with the lap map on every window of 1..LMAX bits
"""
import sys
from itertools import product

STATES = {'f': (1, 'g', 'f'), 'g': (0, 'f', 'k'), 'k': (1, 'k', 'k')}   # (flip, next after 0, next after 1)


def lap_map(v):
    """LAP_COUNTER.md section 2, v[0] = rightmost bit. Returns the new bits, or None when the carry leaves."""
    v = list(v); i = 0; n = len(v)
    while True:
        while i < n and v[i] == 1:
            i += 1
        if i >= n - 1:
            return None
        if v[i + 1] == 1:
            v[i + 1] = 0
            break
        v[i + 1] = 1
        i += 2
    return [1 - b for b in v]


def transducer(v):
    s = 'f'; out = []
    for b in v:
        flip, n0, n1 = STATES[s]
        out.append(b ^ flip)
        s = n0 if b == 0 else n1
    return out, s


def main(lmax):
    n = 0
    for L in range(1, lmax + 1):
        for v in product((0, 1), repeat=L):
            want = lap_map(v)
            got, s = transducer(v)
            if want is None:
                assert s != 'k', v
            else:
                assert s == 'k' and got == want, v
            n += 1
    print(f"transducer = lap map on all {n} windows of 1..{lmax} bits")


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
