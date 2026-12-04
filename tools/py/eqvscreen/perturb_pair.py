"""Do two machines that follow the same turns also halt together on nearby tapes?

Takes turn snapshots of X (from tools/c/turnsnap.c), flips 1 to 3 random cells, and runs X from the perturbed tape
and Y from the same tape in the renamed state (tools/c/runfrom.c), each for at most STEPS steps or NEV turns.
Prints how often the outcomes (halt / turn list / no further turn) agree, and the first few disagreements.

usage: python3 perturb_pair.py X Y MAP SNAPS FIRST LAST N SEED [STEPS NEV]
  MAP: Y's state for X's A..F, e.g. EFBCAD.  SNAPS: turnsnap output of X.  FIRST..LAST: snapshot lines to use (0-based).
example (F02/F03, REDUCED_EQUIVALENCE_SCREEN.md):
  ./turnsnap 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 3000000000 > x.txt
  python3 perturb_pair.py 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- EFBCAD x.txt 20 39 400 1
"""
import collections
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

RUNFROM = "./runfrom"


def run(m, s, t, steps, nev):
    out = [x for x in subprocess.run([RUNFROM, m, s, t, str(steps), str(nev)], capture_output=True,
                                     text=True).stdout.split("\n") if x]
    kind = "HALT" if out[-1].startswith("HALT") else "NOEV" if out[-1] == "NOEV" else "OK"
    evs = [" ".join(z.split()[1:]) for z in (out[:-1] if kind != "OK" else out)]
    return kind, evs


def main():
    x, y, mp, snaps, first, last, n, seed = sys.argv[1:9]
    steps = int(sys.argv[9]) if len(sys.argv) > 9 else 200_000_000
    nev = int(sys.argv[10]) if len(sys.argv) > 10 else 6
    mp = dict(zip("ABCDEF", mp))
    snap = [line.split() for line in open(snaps)]
    rng = random.Random(int(seed))
    jobs = []
    for _ in range(int(n)):
        i = rng.randrange(int(first), int(last) + 1)
        t = list(snap[i][5])
        for _ in range(rng.choice([1, 1, 2, 3])):
            j = rng.randrange(1, len(t) - 1)
            if t[j] != "[":
                t[j] = "1" if t[j] == "0" else "0"
        jobs.append((i, snap[i][4], "".join(t)))

    def one(job):
        i, s, t = job
        return job, run(x, s, t, steps, nev), run(y, mp[s], t, steps, nev)

    tally, shown = collections.Counter(), 0
    with ThreadPoolExecutor(8) as ex:
        for job, a, b in ex.map(one, jobs):
            k = min(len(a[1]), len(b[1]))
            tally[(a[0], b[0], "same" if a == b else "same turns so far" if a[1][:k] == b[1][:k] else "different turns")] += 1
            if a[0] != b[0] and "HALT" in (a[0], b[0]) and shown < 10:
                shown += 1
                print("halts differ:", job[0], job[1], job[2], a, b)
    for key, v in sorted(tally.items()):
        print(*key, v, sep="\t")


if __name__ == "__main__":
    main()
