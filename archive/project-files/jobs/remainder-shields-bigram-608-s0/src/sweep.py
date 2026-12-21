#!/usr/bin/env python3
"""Sweep shard SHARD of NSH over machines.txt with modrle3 (bigram tails, run lengths mod M, weights mod W).
Result per machine: first SAFE setting, or NONE (every setting reached a halting abstract configuration or a limit)."""
import subprocess, sys, time
import longrun
shard, nsh = int(sys.argv[1]), int(sys.argv[2])
ms = [l.split()[0] for l in open("machines.txt") if l.strip()][shard::nsh]
st = longrun.load(default={"i": 0, "res": {}})
if "--verify" in sys.argv:
    assert st["i"] == len(st["res"]) and st["i"] <= len(ms); print("ok", st["i"]); sys.exit(0)
def grid():
    for T in (2, 3, 4, 6):
        for K in (1, 2, 3, 4):
            for M in (1, 2, 3, 4, 6, 8, 12, 16, 24):
                for W in (0, 2, 3, 4, 6, 8, 12):
                    if W and (M % W or W > M): continue
                    if 2 * (T - 1 + M) > 64: continue
                    yield T, M, K, W
while st["i"] < len(ms):
    m = ms[st["i"]]; out = "NONE"; lim = 0
    for T, M, K, W in grid():
        try:
            r = subprocess.run(["./modrle3", m, str(T), str(M), str(K), str(W), "300000"], capture_output=True, text=True, timeout=20).stdout.strip()
        except subprocess.TimeoutExpired:
            r = "TIMEOUT"
        if r.startswith("SAFE"):
            out = "SAFE T=%d M=%d K=%d W=%d %s" % (T, M, K, W, r); break
        if not r.startswith("HALT"): lim += 1
    st["res"][m] = out + ("" if out.startswith("SAFE") else " limits=%d" % lim)
    st["i"] += 1
    longrun.atomic_write("results.txt", "".join("%s %s\n" % kv for kv in st["res"].items()))
    longrun.save(st, progress="%d/%d machines, safe=%d" % (st["i"], len(ms), sum(v.startswith("SAFE") for v in st["res"].values())))
print("done")
