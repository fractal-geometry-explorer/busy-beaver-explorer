"""Does the zone's content matter for halting?  Run the zone model from random upper zones (trusted computation).

usage: gcc -O3 -o /tmp/zonemodel c/zonemodel.c
       python3 py/randzones.py /tmp/zonemodel COUNT RECORDS MAXLEN [SEED]
       python3 py/randzones.py bare COUNT STEPS LEN [SEED]

Each run starts from the cycle start  w LOW 1 1 (0110110111)^2 011011011 B> 0  with w a uniformly random string of
0s and 1s of random length below MAXLEN (c/zonemodel.c, INIT=w, body cut to 31 words) and goes on for RECORDS right
records.  Prints how many runs halted and the largest zone seen.  Four runs at a time.  With `bare`, for comparison:
the machine in state B at the right end of LEN random cells, blank to the right (no LOW, no body), for STEPS steps.

Results (6 December 2026): 1,000 zones of length below 400, 20,000 right records each (about 2,800 cycles): no halt;
100 zones of 20,000 random cells, 20,000 right records each: no halt.  For comparison, the machine started in state B
on 400 random cells, blank to its right (no LOW, no body), halts within 20,000 steps in about a quarter of the tries
(`bare 2000 20000 400`).
"""
import collections
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor


def one(args):
    exe, w, recs = args
    out = subprocess.run([exe, "30", str(recs), str(recs)], env={"INIT": w}, capture_output=True, text=True).stdout
    last = out.strip().splitlines()[-1]
    return len(w), last


TM = "1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA"


def bare(count, steps, n, rng):
    tr = {}
    for s, g in enumerate(TM.split("_")):
        for b in range(2):
            t = g[3 * b:3 * b + 3]
            tr[s, b] = None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    halts = 0
    for _ in range(count):
        tape = collections.defaultdict(int, {i: rng.randrange(2) for i in range(-n, 0)})
        p, s = 0, 1
        for _ in range(steps):
            t = tr[s, tape[p]]
            if t is None:
                halts += 1
                break
            tape[p], p, s = t[0], p + t[1], t[2]
    print(f"bare: {halts} of {count} halted within {steps} steps")


def main():
    if sys.argv[1] == "bare":
        bare(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1))
        return
    exe, count, recs, maxlen = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    jobs = [(exe, "".join(rng.choice("01") for _ in range(rng.randrange(maxlen))), recs) for _ in range(count)]
    with ThreadPoolExecutor(4) as ex:
        res = list(ex.map(one, jobs))
    kinds = collections.Counter(last.split(":")[0] for _, last in res)
    print(f"{count} random zones (length < {maxlen}), {recs} right records each:", dict(kinds))
    for n, last in res:
        if not last.startswith("END"):
            print(n, last)
    print("largest zone:", max(int(last.split()[-1]) for _, last in res if last.startswith("END")))


if __name__ == "__main__":
    main()
