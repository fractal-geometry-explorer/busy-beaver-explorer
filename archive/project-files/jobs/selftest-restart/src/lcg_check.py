#!/usr/bin/env python3
"""Closed form for lcg.c: prints x after n steps.  With --verify, checks $LR_CKPT/state.bin against it."""
import os, struct, sys
A, C, M = 6364136223846793005, 1442695040888963407, 1 << 64
def x_after(n):
    a, c, ra, rc = A, C, 1, 0          # compose the affine map with itself by squaring
    while n:
        if n & 1: ra, rc = a * ra % M, (a * rc + c) % M
        a, c = a * a % M, (a * c + c) % M
        n >>= 1
    return (ra * 1 + rc) % M
if "--verify" in sys.argv:
    magic, n, x = struct.unpack("<3Q", open(os.path.join(os.environ.get("LR_CKPT", "."), "state.bin"), "rb").read())
    ok = x == x_after(n)
    print("checkpoint n=%d x=%016x %s" % (n, x, "matches the closed form" if ok else "DOES NOT MATCH"))
    sys.exit(0 if ok else 1)
print("%016x" % x_after(int(sys.argv[1])))
