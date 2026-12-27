#!/usr/bin/env python3
"""canon.py CHECKPOINT OUTPREFIX [MU0]: the packed state (lean/Seg.lean, `canon`) of a c/jump.cpp checkpoint.

Writes OUTPREFIX.st (text: kind p r / first list / second list / m / k), OUTPREFIX.u and OUTPREFIX.s (the two big
numbers, little-endian bytes).  Not trusted: the Lean segment theorems compare what Lean computes with these."""
import sys, struct, numpy as np

def read_list(f):
    n, = struct.unpack('<Q', f.read(8))
    b = np.frombuffer(f.read(((n + 63) // 64) * 8), dtype=np.uint8)
    return np.unpackbits(b, bitorder='little')[:n]          # file order: bit i = Lean list element n-1-i

def pack(bits):
    return np.packbits(bits, bitorder='little').tobytes().rstrip(b'\0')

def main():
    ck, out = sys.argv[1], sys.argv[2]
    mu0 = int(sys.argv[3]) if len(sys.argv) > 3 else 512
    with open(ck, 'rb') as f:
        cnt = struct.unpack('<9q', f.read(72)); kind, p, r, zk = struct.unpack('<4i', f.read(16))
        w, O, s = read_list(f), read_list(f), read_list(f)
    hasZ = kind == 2 and zk != 0
    if kind == 0: O = O[:0]
    if kind == 2:
        s = s[:0]; r = 0
        if not hasZ: O = O[:0]
    crossing = kind == 1 or hasZ
    F = O if crossing else w                                  # the far list, far end first
    n = len(F)
    ev = np.flatnonzero(F[0::2])
    ilrun = int(ev[0]) if len(ev) else n // 2
    m = min(ilrun, max(0, n - mu0) // 2)
    u = pack(F[1:2 * m:2])
    win = F[2 * m:][::-1]                                     # Lean order: nearest first
    sbits = s[::-1]                                           # Lean order: head first = bit 0 of the number
    name = {0: 'T', 1: 'T2', 2: 'EOZ' if hasZ else 'EO'}[kind]
    tostr = lambda a: ''.join('1' if x else '0' for x in a)
    first = tostr(w[::-1]) if crossing else tostr(win)
    second = tostr(win) if crossing else ''
    with open(out + '.st', 'w') as f:
        f.write(f"{name} {int(p)} {int(r)}\n{first}\n{second}\n{m}\n{len(sbits)}\n")
    open(out + '.u', 'wb').write(u)
    open(out + '.s', 'wb').write(pack(sbits))
    print(f"list step {cnt[0]} kind {name} far {n} bulk pairs {m} window {len(win)} frozen {len(sbits)}")

main()
