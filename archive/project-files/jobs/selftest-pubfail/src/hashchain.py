#!/usr/bin/env python3
"""Example long job: N-fold iterated SHA-256. Deterministic, so an interrupted-and-resumed run
must give exactly the same final digest as an uninterrupted one.  Usage: hashchain.py N [--verify]"""
import hashlib, sys, time
import longrun                       # the wrapper puts longrun.py next to the program

N = int(sys.argv[1])
st = longrun.load(default={"n": 0, "x": b"busy beaver", "mid": {}})
if "--verify" in sys.argv:           # cheap self-check of a restored checkpoint: redo the last 100k steps
    k = max(m for m in st["mid"]) if st["mid"] else None
    if k is not None and k < st["n"]:
        x = st["mid"][k]
        for _ in range(st["n"] - k):
            x = hashlib.sha256(x).digest()
        assert x == st["x"], "checkpoint does not follow from its own earlier record"
    print("verify ok at n=%d" % st["n"]); sys.exit(0)
last = time.time()
while st["n"] < N:
    for _ in range(min(100_000, N - st["n"])):
        st["x"] = hashlib.sha256(st["x"]).digest()
        st["n"] += 1
    if time.time() - last > 5 or st["n"] == N:
        longrun.save(st, progress="n=%d of %d (%.1f%%) x=%s" % (st["n"], N, 100 * st["n"] / N, st["x"].hex()[:16]))
        st["mid"] = {st["n"]: st["x"]}
        last = time.time()
print("FINAL", st["n"], st["x"].hex())
