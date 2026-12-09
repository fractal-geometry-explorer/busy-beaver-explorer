"""Sanity check of a raysim_lr checkpoint ($LR_CKPT/state.bin): header, walls sorted inside [lo, hi],
and the step count in state.bin equals the one in COMMIT and in the STATUS line of results.txt. Exit 1 if not."""
import os, struct, sys
ck = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("LR_CKPT", ".")
b = open(os.path.join(ck, "state.bin"), "rb").read()
hdr = struct.unpack_from("<16q", b, 0); u = struct.unpack_from("<12Q", b, 128); nw, = struct.unpack_from("<Q", b, 224)
walls = struct.unpack_from("<%dq" % nw, b, 232)
N, p, st, lo, hi = hdr[:5]; n = u[0]
ok = N == 1 << 30 and 0 <= st < 6 and 64 <= lo <= p <= hi + 1 and hi < N - 64 and len(b) == 232 + 8 * nw
ok = ok and all(lo <= w < hi for w in walls) and all(a < c for a, c in zip(walls, walls[1:]))
ok = ok and int(open(os.path.join(ck, "COMMIT")).read()) == n
st_line = [l for l in open(os.path.join(ck, "results.txt")) if l.startswith("STATUS ")][-1]
ok = ok and (" steps %d " % n) in st_line
print("checkpoint at step %d, %d walls: %s" % (n, nw, "ok" if ok else "BAD"))
sys.exit(0 if ok else 1)
