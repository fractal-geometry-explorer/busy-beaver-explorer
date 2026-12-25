"""Compare tapememo with direct simulation and with itself.

usage: python3 tools/tapememo/check.py [-j N] [--steps N] [MACHINE...]        (default: the machines of low_gain.txt)

1. tapememo prints state, head place, extent and a hash of the tape after every round (small rounds). A plain simulator
   makes that many steps from blank tape and must see the same, up to --steps steps (default 10^9).
2. Two builds with blocks of 5 and 8 cells, whose trees have nothing in common, are stopped at the same step (10^12, 10^20,
   10^30, 10^60 and 10^100 plus an odd number, as far as the machine gets in a few seconds) and must have the same tape.
"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
PLAIN = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c, char** v) {
  int w[8][2], d[8][2], n[8][2]; const char* m = v[1]; long size = 1L << 24, h = size / 2, lo = h, hi = h; unsigned long t = 0, k;
  for (int s = 0; s * 7 < (int)strlen(m); s++) for (int b = 0; b < 2; b++) { const char* p = m + 7 * s + 3 * b; w[s][b] = p[0] - '0'; d[s][b] = p[1] == 'R' ? 1 : -1; n[s][b] = p[0] == '-' ? -1 : p[2] - 'A'; }
  char* a = calloc(size, 1); int s = 0;
  while (scanf("%lu", &k) == 1) {
    for (; t < k; t++) {
      int b = a[h]; if (n[s][b] < 0) { printf("HALT %lu\n", t); return 0; }
      a[h] = w[s][b]; h += d[s][b]; s = n[s][b]; if (h < lo) lo = h; if (h > hi) hi = h;
      if (h < 2 || h > size - 2) return 1;
    }
    long x = lo, y = hi; while (x < h && !a[x]) x++; while (y > h && !a[y]) y--;
    unsigned long q = 1469598103934665603ul; for (long i = x; i <= y; i++) q = (q ^ a[i]) * 1099511628211ul;
    printf("%lu %c %ld %ld %016lx\n", t, 'A' + s, h - x, y - x + 1, q);
  }
}
"""


def tool(exe, m, *options):
    return subprocess.run([exe, m, "--gb", "1"] + [str(x) for x in options], capture_output=True, text=True, timeout=300).stdout


def check(m, d, steps):
    a = tool(d + "/t8", m, "--budget", 300, "--points", 400, "--seconds", 4)
    pts = [x.split()[1:] for x in a.split("\n") if x.startswith("AT ") and "long" not in x]
    pts = [p for i, p in enumerate(pts) if int(p[0]) <= steps and (i == 0 or p[0] != pts[i - 1][0])]
    r = subprocess.run([d + "/plain", m], input="\n".join(p[0] for p in pts), capture_output=True, text=True, timeout=600)
    got = [x.split() for x in r.stdout.strip().split("\n")]
    bad = sum(x != y for x, y in zip(pts, got)) + abs(len(pts) - len(got))
    same = []
    for e in (12, 20, 30, 60, 100):
        at = 10 ** e + 7919 * e + 1
        x, y = ([z for z in tool(d + f"/t{b}", m, "--stop", at, "--seconds", 6).split("\n") if z.startswith("AT ") or '"reached"' in z] for b in (5, 8))
        if len(x) < 2 or len(y) < 2:
            break
        assert int(x[0].split()[1]) == at
        same.append(x[0] == y[0])
        if "long" in x[0]:
            break
    return m, len(pts), int(pts[-1][0]) if pts else 0, bad, same


def main(argv):
    jobs, steps = 4, 10 ** 9
    while argv[:1] and argv[0].startswith("-"):
        jobs, steps = (int(argv[1]), steps) if argv[0] == "-j" else (jobs, int(argv[1]))
        argv = argv[2:]
    if not argv:
        with open(os.path.join(HERE, "low_gain.txt")) as f:
            argv = f.read().split()
    points = bad = pairs = differ = 0
    with tempfile.TemporaryDirectory() as d:
        with open(d + "/plain.c", "w") as f:
            f.write(PLAIN)
        subprocess.run(["gcc", "-O2", "-w", "-o", d + "/plain", d + "/plain.c"], check=True)
        for b in (5, 8):
            subprocess.run(["g++", "-O2", "-std=c++20", f"-DCELLS={b}", "-o", d + f"/t{b}", os.path.join(HERE, "tapememo.cpp"), "-lgmp"], check=True)
        with ThreadPoolExecutor(jobs) as ex:
            for m, n, last, b, same in ex.map(lambda m: check(m, d, steps), argv):
                print(m, f"{n} tapes to step {last}, {b} wrong; stops {''.join('=' if x else '!' for x in same) or '-'}", flush=True)
                points, bad, pairs, differ = points + n, bad + b, pairs + len(same), differ + same.count(False)
    print(f"{len(argv)} machines: {points} tapes against direct runs, {bad} wrong; {pairs} deep tapes with two block sizes, {differ} differ")
    return bad + differ > 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
