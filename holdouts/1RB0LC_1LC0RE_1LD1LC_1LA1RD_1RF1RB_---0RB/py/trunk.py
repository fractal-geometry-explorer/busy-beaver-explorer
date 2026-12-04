"""The trunk C0(k) = [72k+8, 36k+2] of the era map of 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB, by residue classes.

Era map: `era.py` (nxt_rl = DeepMind's nextStack516 with the halt case). Blank tape reaches [3] at step 5, then
[5, 1], then C0(0) = [8, 2] at era 2.

For a class k = p + q*u (u >= 0) the era map is run on lists of affine forms a + b*u; a parity that depends
on u splits the class (u -> 2u, 2u+1). A class is *closed* when the orbit of C0(k) reaches C0(k+d) for a
constant d (it does, in 27*d eras), with no odd-weight era (DeepMind's even-weight shield then excludes the
halt in each of these eras), no halt, and every comparison decided for all u >= 0 (the one class where a test
depends on u = 0 is split as u = 0, checked concretely, and u >= 1).
Classes still open at modulus 2^K are run concretely on their single member below 2^K.

Result (python3 trunk.py 64): every k < 2^64 is closed, so with the trunk visited at era 27k+2 or skipped
(each closed class jumps from C0(k) to C0(k+d)), the first 27*2^64 eras have even weight and do not halt.

  python3 trunk.py K
"""
import sys
from collections import Counter, deque
import era


class Split(Exception):
    def __init__(s, why):
        s.why = why


def par(v):
    if v[1] % 2:
        raise Split('par')
    return v[0] % 2


def half(v):
    assert v[0] % 2 == 0 and v[1] % 2 == 0
    return (v[0] // 2, v[1] // 2)


def add(v, w):
    return (v[0] + w[0], v[1] + w[1])


def c(x):
    return (x, 0)


def pos(v):
    a, b = v
    if b == 0:
        return a > 0
    if b > 0 and a > 0:
        return True
    raise Split('pos' if b > 0 else 'neg')


def bumpn(R, a):
    if not pos(a):
        return R
    if not R:
        return [add(a, c(-1))]
    return [add(R[0], a)] + R[1:]


def drain(seg, cc, R):
    for i, a in enumerate(seg):
        cc = add(cc, a)
        R = bumpn(R, a)
        if i + 1 < len(seg):
            R = [cc] + R
            cc = c(1)
    return [add(cc, c(1))] + bumpn(R, c(1))


def turn(seg, R):
    c0 = c(1) if not R else add(R[0], c(2))
    R0 = R[1:]
    if pos(seg[0]):
        return drain([add(seg[0], c(-1))] + seg[1:], add(c0, c(2)), R0), 0
    if len(seg) == 1:
        return [add(c0, c(2))] + R0, 0
    return drain([add(seg[1], c(1))] + seg[2:], add(c0, c(1)), R0), 1


def snxt(R):
    """symbolic nxt_rl; returns (list or 'HALT', bonus)"""
    if not R:
        return turn([c(0)], [])
    k = add(R[0], c(1))
    seg = [c(0)]
    i = 1
    while True:
        if i == len(R):
            if par(k) == 1:
                return 'HALT', 0
            seg[0] = add(seg[0], half(k))
            return turn(seg, [])
        if par(k) == 0:
            seg[0] = add(seg[0], half(k))
            return turn(seg, R[i:])
        seg[0] = add(seg[0], half(add(k, c(-1))))
        seg = [c(0)] + seg
        k = R[i]
        i += 1


def trunk_k(R):
    if len(R) != 2:
        return None
    (a0, b0), (a1, b1) = R
    if (a0 - 8) % 72 or b0 % 72:
        return None
    kk = ((a0 - 8) // 72, b0 // 72)
    if (a1, b1) != (36 * kk[0] + 2, 36 * kk[1]):
        return None
    return kk


def C0(k):
    return [72 * k + 8, 36 * k + 2]


def concrete(k, maxe=10000):
    """run from C0(k) to the next trunk point; returns (d, eras) or raises"""
    R = C0(k)
    for e in range(1, maxe):
        R2 = era.nxt_rl(R)
        assert R2 is not None, ("HALT", k)
        assert era.weight(R2) % 2 == 0, ("odd weight", k)
        R = R2
        if len(R) == 2 and (R[0] - 8) % 72 == 0 and R[1] == 36 * ((R[0] - 8) // 72) + 2:
            k2 = (R[0] - 8) // 72
            if k2 != k:
                return k2 - k, e
    raise AssertionError(("no return", k))


def explore(K):
    QMAX = 2 ** K
    stats = Counter()
    pend = []
    dq = deque([(0, 1)])
    while dq:
        p, q = dq.popleft()
        if q > QMAX:
            pend.append((p, q))
            continue
        R = [(72 * p + 8, 72 * q), (36 * p + 2, 36 * q)]
        e = 0
        try:
            while True:
                R, b = snxt(R)
                e += 1
                assert R != 'HALT' and b == 0, ("bad class", p, q, R, b)
                kk = trunk_k(R)
                if kk is not None and kk != (p, q):
                    d = kk[0] - p
                    assert kk[1] == q and e == 27 * d, (p, q, kk, e)
                    stats[d] += 1
                    break
        except Split as s:
            if s.why == 'par':
                dq.append((p, 2 * q)); dq.append((p + q, 2 * q))
            elif s.why == 'pos':
                stats['u=0 concrete'] += 1
                d, e = concrete(p)
                dq.append((p + q, q))
            else:
                raise
    conc = Counter()
    for p, q in pend:
        if p < QMAX:
            d, e = concrete(p)
            conc[d] += 1
    return stats, pend, conc


if __name__ == "__main__":
    K = int(sys.argv[1])
    stats, pend, conc = explore(K)
    print("closed classes by jump d:", dict(stats))
    print("classes open at modulus 2^%d: %d (measure %.3g), their members below 2^%d run concretely, jumps:" %
          (K, len(pend), sum(1 / q for p, q in pend), K), dict(conc))
    print("=> every k < 2^%d: C0(k) reaches C0(k+d) in 27d eras, every era of even weight, no halt" % K)
