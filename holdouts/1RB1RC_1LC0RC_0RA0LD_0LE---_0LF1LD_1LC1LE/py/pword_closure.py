"""n-gram closure on particle words (an experiment; it does not close).

A particle word is the tape at a bounce (head at the left end in state C), cut into blocks of 10s and separators
(psim.py). A letter is a separator (0, 00, 01, ...) or a block length: exact below T, otherwise ">= T" and, with P > 1,
the length mod P; letters right of the first wall are marked frozen. The closure starts from the n-grams of the real
run's words (first NB bounces) and repeats: sample random words whose n-grams are all in the set, instantiate each
">= T" letter with a concrete length, apply the exact bounce map, add the n-grams of the result. It stops when a
sampled word halts (and prints it) or when a round adds nothing.

usage: python3 pword_closure.py N T P SEED [NB] [ROUNDS]
Result (14 December 2026): no closure for N = 3..6, T = 4, 8, 16, P = 1, 2, 4; every run meets a halting word
within 7 to 21 rounds, always through a first wall that meets a frozen 01 wall (see README, "Walls meeting walls").
"""
import collections
import random
import sys

import psim

WALLS = {"00", "01", "000", "001", "011", "0000", "0001", "00000"}


def word(toks, T, P):
    out, fz = ["^"], False
    for i, t in enumerate(toks):
        if isinstance(t, int):
            c = "b%d" % t if t < T else "b%dm%d" % (T, t % P)
        else:
            c = "s" + t
        if i > 0 and not fz and isinstance(t, str) and (t in WALLS or len(t) > 2):
            out.append(c + "W")
            fz = True
        else:
            out.append(c + ("f" if fz else ""))
    return out + ["$"]


def grams(w, n):
    return {tuple(w[i:i + n]) for i in range(len(w) - n + 1)}


def concrete(w, T, P):
    toks = []
    for x in w[1:-1]:
        y = x[1:].rstrip("fW")
        if x[0] == "s":
            toks.append(y)
        elif "m" in y:
            a, r = map(int, y.split("m"))
            m = a + random.choice([0, 1, 2, 3, 5, 9, 17])
            toks.append(m + (r - m) % P)
        else:
            toks.append(int(y))
    return toks


def main(argv):
    n, T, P, seed = map(int, argv[:4])
    NB = int(float(argv[4])) if len(argv) > 4 else 200000
    rounds = int(argv[5]) if len(argv) > 5 else 200
    random.seed(seed)
    G = set()
    psim.run(NB, log=lambda nb, toks: G.update(grams(word(toks, T, P), n)))
    print("real n-grams", len(G), flush=True)
    for rnd in range(rounds):
        succ = collections.defaultdict(list)
        for g in G:
            succ[g[:-1]].append(g[-1])
        starts = [g for g in G if g[0] == "^"]
        new, halts = set(), []
        for _ in range(3000):
            w = list(random.choice(starts))
            while w[-1] != "$" and len(w) < 100 and tuple(w[-(n - 1):]) in succ:
                w.append(random.choice(succ[tuple(w[-(n - 1):])]))
            if w[-1] != "$":
                continue
            toks = concrete(w, T, P)
            out, _, _ = psim.bounce(toks)
            if out == "HALT":
                halts.append(toks)
                continue
            new |= grams(word(out, T, P), n) - G
        print("round", rnd, "n-grams", len(G), "new", len(new), "halting words", len(halts), flush=True)
        if halts:
            print("HALTING WORD", " ".join(str(t) if isinstance(t, int) else "." + t for t in min(halts, key=len)))
            return
        if not new:
            print("CLOSED (by sampling only; not a proof)")
            return
        G |= new


if __name__ == "__main__":
    main(sys.argv[1:])
