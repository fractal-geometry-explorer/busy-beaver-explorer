"""Check DeepMind's exc2_halts on random small stacks: from  encGen gL <D encGen ((0,2) :: GR)  the machine
1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA halts.  encGen [(a, m), ...] = 0^(a+1) 1^(m+1) ... read away from the
head on either side; the head (state D) is on the first cell of the left part.
usage: python3 exc2check.py N [maxsize] [budget]"""
import random, sys
M = "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA"
T = {}
for s, g in enumerate(M.split("_")):
    for r in range(2):
        x = g[3 * r:3 * r + 3]
        T[(s, r)] = None if x[2] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)


def enc(G):
    out = []
    for a, m in G:
        out += [0] * (a + 1) + [1] * (m + 1)
    return out


def run(gL, GR, budget):
    left = enc(gL)            # left[0] is the head cell, then further left
    right = enc([(0, 2)] + GR)
    tape = {}
    for i, v in enumerate(left):
        tape[-i] = v
    for i, v in enumerate(right):
        tape[1 + i] = v
    p, s = 0, 3
    for k in range(budget):
        tr = T[(s, tape.get(p, 0))]
        if tr is None:
            return k + 1
        w, d, s2 = tr
        tape[p] = w; p += d; s = s2
    return None


if __name__ == "__main__":
    n = int(sys.argv[1]); mx = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    budget = int(float(sys.argv[3])) if len(sys.argv) > 3 else 10**6
    random.seed(1)
    worst = 0
    for t in range(n):
        gL = [(random.randint(0, mx), random.randint(0, mx)) for _ in range(random.randint(0, 5))]
        GR = [(random.randint(0, mx), random.randint(0, mx)) for _ in range(random.randint(0, 5))]
        k = run(gL, GR, budget)
        assert k is not None, (gL, GR)
        worst = max(worst, k)
    print("all", n, "halt; longest", worst, "steps")
