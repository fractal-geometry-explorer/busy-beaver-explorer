"""1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- (and its partner ..._1RC---): DeepMind's segmented step map `next`.

Transcribed clause for clause from tools/deepmind/segmented/pair-1RB1LA/parts/shared.lean, with each `List Bool`
(little-endian: the head is bit 0) stored as a pair (length, value). On that encoding
  incB^n (l, v)          = (max(l, bitlen(v + n)), v + n)
  rem (l, v)             = 2^l - 1 - v              (the list read with false = 1, true = 0)
  splitT (l, v)          = (tz(v), (l - tz(v) - 1, v >> (tz(v) + 1)))   for v != 0, and (l, (0, 0)) for v = 0
  true in (l, v)         = v != 0
The state is (mode, wl, wv, zl, zv) for DeepMind's (mode, w, z). Lean proves for both machines of the pair
  halts_iff_next : IsHalt target ↔ ∃ k, iterWordMacro next k s0 = none
(SegPair1RB1LA.lean). `none` comes only from nMode0Body (k0 + 1, []): in mode 0, after the left counter is counted
into the right one, the right counter z1 is false^k 1 with its single true in the last place.
"""
from maps._common import Stuck

MACHINE = "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---"
LEAN = ("tools/deepmind/segmented/pair-1RB1LA/SegPair1RB1LA.lean: next, s0, halts_iff_next (both 0RB--- and "
        "1RC--- tables), halts_iff_pair")
VARS = ("mode", "wl", "wv", "zl", "zv")
START = (0, 2, 0, 1, 1)
HALT = ("mode 0: after z += rem(w) + 1 (z padded to |w| + 1 cells) the right counter is 0^k 1 with its only 1 in "
        "its last cell")
KIND = "segmented-counter"
BOUND = ("AuditPair.lean evaluates 7 states; nextcheck.py checks 8 transitions against both machines (3e7 steps); "
         "the equivalent Coq model orbit (c/model23.c) ran 400,000 rounds")


def _tz(v):
    return (v & -v).bit_length() - 1


def _inc(n, l, v):
    v2 = v + n
    return max(l, v2.bit_length()), v2


def _tom0(wl, wv):
    l, v = _inc(1, wl, wv)
    return (0, l, v, 1, 1), "toM0"


def _ones(K, w2l, w2v, sl, sv):
    if K % 2 == 0:
        n = 3 * (K // 2)
        wl = n + 1 + w2l
        wv = (1 << n) - 1 + (w2v << (n + 1))
        if sv != 0:
            return (2, wl, wv, sl, sv), "ones_even"
        return _tom0(wl, wv)
    n = 3 * (K // 2) + 2
    wl = n + 1 + w2l
    wv = (1 << n) + (w2v << (n + 1))
    if sv != 0:
        return (1, wl, wv, sl, sv), "ones_odd"
    return _tom0(wl, wv)


def _oneT(w0l, w0v, sl, sv):
    if sv != 0:
        return (2, w0l + 1, 2 * w0v, sl, sv), "oneT"
    return _tom0(w0l + 1, 2 * w0v)


def _oneF(k0, w0l, w0v, sl, sv):
    l, v = _inc((1 << (k0 + 2)) - 2, w0l, w0v)
    return _ones(k0 + 1, l, v, sl, sv)


LIMIT = 1 << 34   # engine guard: a list of 2^34 cells is far beyond any run; lengths above it are not orbit states


def step(s):
    mode, wl, wv, zl, zv = s
    if mode not in (0, 1, 2) or wl < 0 or zl < 0 or wv < 0 or zv < 0:
        raise Stuck("not a state")
    if wl > LIMIT or zl > LIMIT:
        raise Stuck("list length above the engine guard 2^34")
    if wv.bit_length() > wl or zv.bit_length() > zl:
        raise Stuck("value longer than its list")
    if mode == 0:
        L = wl
        ul = max(zl, L) + 1
        r = (1 << wl) - 1 - wv
        z1l, z1v = _inc(r + 1, ul, zv)
        k1 = _tz(z1v)
        s1l = z1l - k1 - 1
        s1v = z1v >> (k1 + 1)
        if k1 == 0:
            return _oneT(L, 0, s1l, s1v)
        if s1l == 0:
            return None, "H"
        return _oneF(k1 - 1, L, 0, s1l, s1v)
    if zv == 0:
        raise Stuck("z has no true (outside ValidSeg)")
    k = _tz(zv)
    sl = zl - k - 1
    sv = zv >> (k + 1)
    wil, wiv = _inc((1 << (k + 1)) - 1, wl, wv)
    if mode == 1:
        return _ones(k, wil, wiv, sl, sv)
    z1l, z1v = _inc(1, sl + 1, sv)
    if k % 2 == 0:
        n = 3 * (k // 2) + 1
        w0l = n + 1 + wil
        w0v = (1 << n) + (wiv << (n + 1))
        if z1v == 0:
            raise Stuck("unreachable: z1 = 0 after an increment")
        k1 = _tz(z1v)
        s1l = z1l - k1 - 1
        s1v = z1v >> (k1 + 1)
        if k1 == 0:
            return _oneT(w0l, w0v, s1l, s1v)
        return _oneF(k1 - 1, w0l, w0v, s1l, s1v)
    n = 3 * (k // 2 + 1)
    return (0, n + 1 + wil, (1 << n) + (wiv << (n + 1)), z1l, z1v), "m2odd"


def margin(s):
    """Mode 0 only. X = z + rem(w) + 1 is the Coq model's right counter at the start of a round (L = |w|), and the
    map halts here iff X = 2^L (or 2^(L+1)). The engine reports closeness = (bits of the state) - margin; this
    margin makes that closeness L - bits(|X - 2^L|), the number of top bits of the corner that X matches (the
    quantity c/model23.c tracks as bits(|X - 2^L|) / L)."""
    mode, wl, wv, zl, zv = s
    if mode != 0 or wl > LIMIT or zl > LIMIT:
        return None
    X = zv + (1 << wl) - wv
    d = min(abs(X - (1 << wl)), abs(X - (1 << (wl + 1))))
    B = max(wl.bit_length(), wv.bit_length(), zl.bit_length(), zv.bit_length())
    return d.bit_length() + B - wl
