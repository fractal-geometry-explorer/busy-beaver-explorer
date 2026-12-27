"""The run of 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF as rounds S -> x A(S) on words, with one travelling defect.

usage: python3 py/defect.py rounds N    the rounds from 13 to N, next to the shared odometer map (tools/outside/counters)
       python3 py/defect.py random N    N random tapes with at most one defect: one visit A(S) on the machine itself
       python3 py/defect.py need N      how many visits the defect of each round needs, and how many it gets

A(S) is what a visit makes of the half tape S right of the head. Words L = 1010, O = 000, I = 100 (O and I are the
binary digits 0 and 1, L doubles a carry), defects x = 10, 1 and z = 0:
  A(L W) = L A(A(W))     A(O W) = I W           A(I W) = O A(W)          A(blank) = I
  A(x O W) = O x W       A(x I W) = L A(1 W)    A(x L W) = L A(A(x W))   A(z W) = 1 W
  A(1 O W) = O 1 W       A(1 L W) = x O W       A(1 I L W) = O I A(A(x W))
  A(1 I I W) = O I A(1 W)                       A(1 I O W) = O L A(A(W))   (the defect is gone)
In front of blank tape x and 1 are I, z is O, and x I is L.
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "outside", "counters"))
M = "1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF"
BITS = {"L": "1010", "O": "000", "I": "100", "x": "10", "1": "1", "z": "0"}
S13 = "LLLLLLLLLLxOIILIIOIILLOOOIOL"        # the tape at the start of round 13


def visits(w, n):
    """w after n visits of A in a row; w is a string of words and at most one defect"""
    out = []
    i = 0
    w = list(w)
    while n:
        if i == len(w):
            w.append("O")
        if i == len(w) - 1 and w[i] in "x1z":      # a defect at the blank end is a word
            w[i] = "I" if w[i] in "x1" else "O"
        t = w[i]
        if t == "L":
            out.append(t)
            n *= 2
            i += 1
        elif t in "OI":
            v = (t == "I") + n
            out.append("OI"[v & 1])
            n = v >> 1
            i += 1
        else:
            u = w[i + 1] if i + 1 < len(w) else "O"
            rest = i + 2
            if t == "z":
                w[i] = "1"
            elif u == "O":
                w[i:rest] = ["O", t]
            elif t == "x" and u == "I":
                w[i:] = ["L"] + list(visits(["1"] + w[rest:], 1))
            elif t == "x":
                w[i:] = ["L"] + list(visits(["x"] + w[rest:], 2))
            elif u == "L":
                w[i:rest] = ["x", "O"]
            else:
                u = w[i + 2] if i + 2 < len(w) else "O"
                new = {"O": "L", "I": "I", "L": "I"}[u]
                tail, k = {"O": ([], 2), "I": (["1"], 1), "L": (["x"], 2)}[u]
                w[i:] = ["O", new] + list(visits(tail + w[i + 3:], k))
            n -= 1
    return "".join(out) + "".join(w[i:])


def cells(w):
    return "".join(BITS[t] for t in w).rstrip("0")


def marks(w):
    return sum(t not in "LOI" for t in w)


def rounds(n):
    w = S13
    for k in range(13, n + 1):
        yield k, w
        a = visits(w, 1).rstrip("O")
        if a.endswith("xI"):
            a = a[:-2] + "L"
        if marks(a):
            raise SystemExit(f"round {k}: the defect is still there")
        m = len(a) - len(a.lstrip("L"))             # x L = 10 1010 = L x
        w = "L" * m + "x" + a[m:]


def odometer_rounds(n):
    import odometer
    o, s = odometer.start(M)
    k = 0
    while k <= n:
        o.step(s)
        if s[0] == "R" and not s[1]:
            k += 1
            yield k, "".join(map(str, s[2][::-1])).rstrip("0")


def table():
    return {("ABCDEF"[i], b): row[3 * b:3 * b + 3] for i, row in enumerate(M.split("_")) for b in (0, 1)}


def machine_visit(s, limit=10 ** 6):
    """the machine from state C on the first cell of s with 1, 0 behind it, until it leaves both, in state A"""
    T, tape, p, q = table(), {-1: "1", -2: "0"}, 0, "C"
    tape.update(enumerate(s))
    for _ in range(limit):
        if p == -3:
            assert q == "A" and tape[-1] == "0" and tape[-2] == "1"
            return "".join(tape.get(i, "0") for i in range(max(tape) + 1)).rstrip("0")
        r = T[q, int(tape.get(p, "0"))]
        if r == "---":
            return "halt"
        tape[p] = r[0]
        p += 1 if r[1] == "R" else -1
        q = r[2]
    return None


def need_x(w):
    """visits of A after which x w and 1 w have no defect (w without defect)"""
    x = one = x2 = one2 = 0                     # x2, one2: the values one word further on
    for i in range(len(w) - 1, -1, -1):
        t, u = w[i], w[i + 1] if i + 1 < len(w) else "O"
        if t == "O":
            new = 2 * x + 1, 2 * one + 1
        elif t == "L":
            new = (x + 1) // 2, 2 * x + 2
        else:
            new = one // 2 + (i + 1 < len(w)), 1 if u == "O" else max(1, 4 * one2 - 5 if u == "I" else 4 * x2 - 9)
        x2, one2, (x, one) = x, one, new
    return x, one


def main(a):
    if a[:1] == ["rounds"]:
        n = int(a[1])
        theirs = dict(odometer_rounds(n))
        for k, w in rounds(n):
            assert theirs[k] == cells(w), k
        print(f"rounds 13 to {n}: the same tapes as the odometer map; every defect died in its round")
    elif a[:1] == ["random"]:
        rnd, n, done = random.Random(1), int(a[1]), 0
        while done < n:
            w = [rnd.choice("LOI") for _ in range(rnd.randint(0, 9))]
            if rnd.random() < .9:
                w.insert(rnd.randint(0, len(w)), rnd.choice("x1z"))
            v = visits(w, 1)
            assert marks(v) <= 1, w
            got = machine_visit(cells(w))
            if got is None:
                continue
            assert got == cells(v), (w, v, got)
            done += 1
        print(n, "random tapes with at most one defect: A(S) is the same on the machine, no halt, at most one defect")
    elif a[:1] == ["need"]:
        n, worst = int(a[1]), {}
        for k, w in rounds(n):
            m = w.index("x")
            assert w[:m] == "L" * m
            need, _ = need_x(w[m + 1:])
            assert need <= 2 ** m
            worst[need] = worst.get(need, 0) + 1
            if k in (13, 14, 15) or k == n:
                print(f"round {k}: the defect stands behind {m} words L, so it gets 2^{m} visits; it needs {need}")
        print("visits needed: number of rounds", dict(sorted(worst.items())))
    else:
        print(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
