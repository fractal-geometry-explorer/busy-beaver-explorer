"""Compare scan.cpp with a plain simulation on random shapes: 12 random holdouts, 60,000 steps, 24 shapes each.

usage: python3 tools/outside/halt_shapes/check_scan.py [SEED]     (about 20 seconds)
"""
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path[:0] = [HERE, os.path.join(REPO, "holdouts")]
import gen  # noqa: E402
from shapes import table  # noqa: E402


def plain(m, steps, shapes):
    T, t, p, q = table(m), {}, 0, 0
    res = [[99, 0, 0, 0] for _ in shapes]
    for k in range(steps):
        a = t.get(p, 0)
        for (s, left, h, right), z in zip(shapes, res):
            if s == q and h == a:
                x = sum(t.get(p - 1 - i, 0) != int(c) for i, c in enumerate(left)) + \
                    sum(t.get(p + 1 + i, 0) != int(c) for i, c in enumerate(right))
                if x < z[0]:
                    z[0], z[1] = x, 0
                if x == z[0]:
                    z[1], z[2] = z[1] + 1, k
                z[3] += x == 1
        if T[q][a] is None:
            break
        t[p], d, q = T[q][a]
        p += d
    return res


def main():
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)

    def word(n):
        return "".join(rnd.choice("01") for _ in range(rnd.randrange(1, n)))
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "scan")
        subprocess.run(["g++", "-O3", "-march=native", "-o", exe, os.path.join(HERE, "scan.cpp")], check=True)
        for m in rnd.sample([r["machine"] for r in gen.load_triage()], 12):
            shapes = [(rnd.randrange(6), word(61), rnd.randrange(2), word(61)) for _ in range(12)]
            shapes += [(q, a[:3], h, b[:2]) for q, a, h, b in shapes]
            out = subprocess.run([exe, m, "60000"], input="\n".join(" ".join(map(str, s)) for s in shapes),
                                 capture_output=True, text=True, check=True).stdout.split("\n")
            got = []
            for line in out:
                if "vis=" in line:
                    d = dict(x.split("=") for x in line.split()[4:])
                    got.append([int(d[k]) for k in ("best", "nbest", "last", "n1")])
            assert got == plain(m, 60000, shapes), m
            print("ok", m)


if __name__ == "__main__":
    main()
