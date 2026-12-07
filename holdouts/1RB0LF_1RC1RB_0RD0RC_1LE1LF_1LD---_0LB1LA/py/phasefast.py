"""Same phase map as py/phasemap.py, faster: the word is kept in one buffer, and the cache peels runs, not cells.

phasemap.run passes each suffix v of the word around as a new bytes object and builds a fresh tape for every sweep,
so a phase costs several copies of the word per sweep.  Here the word lives in one bytearray `tape`; run(start, ...)
works on the suffix tape[start:], and a sweep runs in place on it (C, c/sweep_fast.c) with the block appended to the
right.  A sweep that reads left of the suffix is undone from a saved copy.  The cache, its keys (suffix contents,
K mod 4, Z mod 4) and the order of the sweeps are those of phasemap.run, so the results are the same; phases() is
checked against phasemap.phases (python3 py/phasefast.py --compare N).
"""
import ctypes
import hashlib
import os
import sys
sys.set_int_max_str_digits(0)  # step counts pass 4300 digits near phase 7140

import phasemap as P

tape = bytearray()
memo = {}
stats = {"sweeps": 0}
B0, BASE = P.B0, P.BASE
VERIFY = os.environ.get("PHASEFAST_VERIFY") == "1"


def local(start, k, z):
    """One sweep on tape[start:] 1^(B0+k) 0^(B0+z), in place.  None (tape unchanged) if it reads left of start."""
    global tape
    stats["sweeps"] += 1
    with memoryview(tape) as mv:
        save = bytes(mv[start:])
    nv = len(tape) - start
    K0, Z0 = B0 + k, B0 + z
    tape += b"\x01" * K0 + bytes(Z0 + 64)
    n = len(tape) - start
    cbuf = (ctypes.c_ubyte * n).from_buffer(tape, start)
    lo, hi, hs = ctypes.c_long(), ctypes.c_long(), ctypes.c_long()
    i = P._lib.sweep(cbuf, n, nv + K0 + Z0 - 1, 0, ctypes.byref(lo), ctypes.byref(hi), ctypes.byref(hs))
    del cbuf
    if i == -1:
        raise P.Halt(f"E reads a 1 {hs.value} steps into a sweep of {save.hex()} K0={K0} Z0={Z0}")
    if i == -2:
        tape[start:] = save
        return None
    if i == -3:
        raise RuntimeError("buffer")
    q = start + hi.value
    Z = 0
    K = 0
    while q >= start and tape[q] == 0:
        Z += 1
        q -= 1
    while q >= start and tape[q] == 1:
        K += 1
        q -= 1
    del tape[q + 1:]
    dK = K0 - K
    dZ = Z - Z0
    return (1, dK, 0, dZ, 0, i - 6 * K0 - 2 * Z0, max(dK, 0)), (k - dK) % 4, (z + dZ) % 4, save


def peel(start):
    """Start of the inner suffix: past the whole run of equal cells at start (phasemap.run peels one cell).  Any
    split is exact, since a cached run is only reused on the same suffix; peeling runs makes the recursion as deep
    as the word has runs, not cells, and cuts the sweeps per phase about 20-fold."""
    t = tape
    b = t[start]
    j = start + 1
    n = len(t) - BASE
    while j < n and t[j] == b:
        j += 1
    return j


def pack(start):
    """tape[start:] as (first cell, number of cells, run lengths as uint32 bytes), by c/sweep_fast.c's rle_enc."""
    n = len(tape) - start
    if n == 0:
        return (0, 0, b"")
    cap = n
    out = (ctypes.c_uint * cap)()
    src = (ctypes.c_ubyte * n).from_buffer(tape, start)
    k = P._lib.rle_enc(src, n, out, cap)
    first = tape[start]
    del src
    return (first, n, bytes(memoryview(out).cast("B")[:4 * k]))


def unpack(p):
    first, n, runs = p
    buf = bytearray(n)
    if n:
        r = (ctypes.c_uint * (len(runs) // 4)).from_buffer_copy(runs)
        P._lib.rle_dec(r, len(runs) // 4, first, (ctypes.c_ubyte * n).from_buffer(buf))
    return buf


def run(start, k, z, budget):
    # The cache is keyed by a SHA-1 digest of the suffix (hashed in place) and keeps the result run-length packed
    # (c/sweep_fast.c; the word is long runs, so a few % of its size).  A wrong hit needs a SHA-1 collision between
    # two suffixes of equal length.  With PHASEFAST_VERIFY=1 each entry also keeps the packed suffix and every hit is
    # compared with the real one (slower; --compare uses it).
    with memoryview(tape) as mv:
        h = hashlib.sha1(mv[start:]).digest()
    key = (h, len(tape) - start, k, z)
    v = pack(start) if VERIFY else None
    m = memo.get(key)
    if m is not None and m[0][6] <= budget:
        if VERIFY and m[4] != v:
            raise RuntimeError("cache digest collision")
        tape[start:] = unpack(m[1])
        return m[0], m[2], m[3], "esc"
    acc = P.ID
    while True:
        if len(tape) - start > BASE:
            a, k, z, why = run(peel(start), k, z, budget - acc[1])
            acc = P.cat(acc, a)
            if why == "budget":
                return acc, k, z, "budget"
        r = local(start, k, z)
        if r is None:
            memo[key] = (acc, pack(start), k, z, v)
            return acc, k, z, "esc"
        a1, k2, z2, save = r
        if acc[1] + a1[6] > budget:
            tape[start:] = save         # phasemap.run does not keep this sweep
            return acc, k, z, "budget"
        acc = P.cat(acc, a1)
        k, z = k2, z2


def phases(start=None):
    global tape
    if start is None:
        n, t, K, Z, w = 0, 2, 2, 1, b""
    else:
        n, t, K, Z, w = start
    Kp = K
    while True:
        if K >= P.TH:
            tape = bytearray(bytes(P.PAD) + w)
            acc, _, _, _ = run_top(K % 4, Z % 4, K - P.TH)
            cnt, D, SD, E, SZ, T, _ = acc
            t += T + 6 * (cnt * K - SD) + 2 * (cnt * Z + SZ)
            K -= D
            Z += E
            w = P.strip(bytes(tape))
        w2, K2, Z2, dt = P.full_sweep(w, K, Z)
        t += dt
        if Z2 == 1 and K2 > K:
            n += 1
            memo.clear()
            yield n, t, K2, Z2, w2, K2 - 2 * Kp
            Kp = K2
        w, K, Z = w2, K2, Z2


def run_top(k, z, budget):
    return run(0, k, z, budget)


def compare(N, start=None):
    a = P.phases(start)
    b = phases(start)
    for _ in range(N):
        x, y = next(a), next(b)
        if x != y:
            print("DIFFER at phase", x[0])
            return False
        print("phase", x[0], "agrees", flush=True)
    return True


if __name__ == "__main__":
    if sys.argv[1] == "--compare":
        VERIFY = True
        sys.exit(0 if compare(int(sys.argv[2])) else 1)
