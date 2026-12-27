#!/usr/bin/env python3
"""Two tests of rules for the tape at the left end, for 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB (needs c/word_test.cpp, built on first use).

  windows.py list SEC            tapes of pieces.txt: which halt before the next start at the left end?
  windows.py close C N K SEC     windows of K neighbouring blocks. A block is a pair z.c; c above C counts mod 5 only, a row of equal pairs
                                 counts up to N ("+": more). Starts with the windows of the machine's own run and adds those of every next
                                 start that a tape made of known windows leads to, until a tape halts or none is new. Every window added
                                 is forced, so a halt means that no rule of this kind (C, N, K) holds the run and keeps halts out.
"""
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from list_map import Run
from pieces import read

HERE = Path(__file__).resolve().parent
TOOL = Path(tempfile.gettempdir()) / "word_test"
TESTERS, SKIP = 4, 16  # testers at once; first starts of the run that are left out


class Nfa:
    def __init__(self):
        self.ids, self.lines = {}, set()

    def node(self, x):
        return self.ids.setdefault(x, len(self.ids))

    def join(self, a, b, label=2):
        self.lines.add(f"{self.node(a)} {self.node(b)} {label}")

    def cells(self, a, b, s, key=None):
        """path a -> b that reads s; paths with the same key share their inner nodes"""
        for i, x in enumerate(s):
            to = b if i == len(s) - 1 else (key or (a, b), s[: i + 1])
            self.join(a, to, x)
            a = to

    def dfa(self, start, end, out):
        self.join(end, end, 0)
        text = f"{len(self.ids)} {self.node(start)} {self.node(end)}\n" + "\n".join(self.lines)
        out.write_text(subprocess.run([TOOL, "det"], input=text, capture_output=True, text=True, check=True).stdout)


def pair(z, c):
    return "0" * (z + 1) + "1" * (c + 3)


def list_nfa():
    """the words of pieces.txt; numbers may be anything from 0 up"""
    A = Nfa()
    for kind, before, ps, after in read():
        a = ("out", before)
        if kind == "front":
            a = ("front", before)
            A.cells("start", a, "1" * (before + 4))
        for i, p in enumerate(ps):
            b = (a, p)
            A.cells(a, b, pair(*p))
            a = b
        A.join(a, "end" if after == "$" else ("in", after))
        if after != "$":
            z, c = after.split(".")
            if c[0] == "*":
                long = ("long", after)
                A.cells(("in", after), long, pair(int(z), int(c[1:])))
                A.cells(long, long, "11111")
                A.join(long, ("out", after))
            else:
                A.join(("in", after), ("out", after))
                A.cells(("out", after), ("out", after), pair(int(z), int(c[:-2])))
    return A


def parse(cells):
    """first block and pairs of a tape"""
    first, *rest = cells.split("0")
    ps, z = [], 0
    for x in rest:
        if x:
            ps.append((z, len(x) - 3))
            z = 0
        else:
            z += 1
    return len(first) - 4, ps


def show(cells):
    first, ps = parse(cells)
    return f"1^{first + 4} " + " ".join(f"{z}.{c}" for z, c in ps)


def windows(first, ps, C, N, K):
    w, i = [("first", first)], 0
    while i < len(ps):
        z, c = ps[i]
        n = 1
        if c > C:
            w.append((z, f"*{c % 5}", 1))
        else:
            while i + n < len(ps) and ps[i + n] == (z, c):
                n += 1
            w.append((z, c, n if n <= N else "+"))
        i += n
    w.append("$")
    return {tuple(w[max(0, i - K + 1) : i + 1]) for i in range(1, len(w))}


def window_nfa(known, C, N, K):
    A = Nfa()
    for w in known:
        before, new = w[:-1], w[-1]
        if len(before) == 1 and before[0][0] == "first":
            A.cells("start", before, "1" * (before[0][1] + 4))
        if new == "$":
            A.join(before, "end")
            continue
        z, c, n = new
        a, long = before, isinstance(c, str)
        if long:
            c = next(x for x in range(C + 1, C + 6) if x % 5 == int(c[1:]))
        for i in range(N + 1 if n == "+" else n):
            b = (w, i)
            A.cells(a, b, pair(z, c), (before, z, c, i))
            a = b
        if long:
            A.cells(a, a, "11111")
        if n == "+":
            A.cells(a, a, pair(z, c))
        A.join(a, w[-(K - 1) :])
    return A


def test(dfa, sec, seed, most):
    ps = [subprocess.Popen([TOOL, "run", dfa, str(sec), str(seed + i), str(most)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) for i in range(TESTERS)]
    outs = [p.communicate() for p in ps]
    lines = [x.split() for o, _ in outs for x in o.splitlines()]
    return [a for a, b in lines if b == "HALT"], [(a, b) for a, b in lines if b != "HALT"], outs[0][1].strip()


def close(C, N, K, sec, dfa):
    known, r, starts, t = set(), Run(), 0, time.time()
    while time.time() - t < 8:
        r.one()
        s = r.s
        if not s.L and (s.m, s.b) == ("F", 1) and s.cur:
            starts += 1
            if starts > SKIP:
                known |= windows(s.cur[1], [p for p, n in s.R[::-1] for _ in range(n)], C, N, K)
    each = seed = 4
    while time.time() - t < sec:
        window_nfa(known, C, N, K).dfa("start", "end", dfa)
        halts, out, counts = test(dfa, each, seed, 20000)
        print(f"{time.time() - t:.0f} s: {len(known)} windows, one tester: {counts}", flush=True)
        if halts:
            return print("halts before the next start:", show(min(halts, key=len)))
        if not out and each > 30:
            return print("no tape found that leads out")
        each *= 1 if out else 2
        seed += TESTERS
        for a, b in out:
            assert windows(*parse(a), C, N, K) <= known
            known |= windows(*parse(b), C, N, K)


def main():
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", TOOL, HERE.parent / "c" / "word_test.cpp"], check=True)
    dfa = Path(tempfile.gettempdir()) / f"words-{'-'.join(sys.argv[1:])}.dfa"
    if sys.argv[1] == "list":
        list_nfa().dfa("start", "end", dfa)
        halts, out, counts = test(dfa, float(sys.argv[2]), 1, 20)
        print("one tester:", counts)
        for a in sorted(set(halts), key=lambda a: (len(a), a))[:20]:
            print("halts before the next start:", show(a))
    else:
        close(*map(int, sys.argv[2:5]), float(sys.argv[5]), dfa)


if __name__ == "__main__":
    main()
