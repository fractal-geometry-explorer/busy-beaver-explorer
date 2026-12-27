"""Find the tables `ends` and `direct` of ../lean/Ends.lean: the end of a build phase, w^k sep 0 0 1^N 0 w^c 0 0 1^d
with sep = 4 or 4 4, followed by up to two words w = 1111110 (k stands for the cells 1^k 0, w = 6, x = 111110 = 5).

usage: python3 ends.py            print the rows, and compare them with ../lean/Ends.lean (8 s)

For each sep and r = N mod 6 one run with large counts is made cell by cell, the result is read off, and then
bbtools.symtm checks the rule for every size.  The smallest k and n for which the symbolic run goes through are taken.
The numbers of moves in the Lean file belong to the runner of SymRun.lean and are not found here.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.symtm import ProofError, prove  # noqa: E402

M = "1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA"
W, X = "1111110", "111110"
PREFIX = [0, 1, 0, 6, 4, 5]
K, C, D = 20, 30, 50                                 # the counts of the cell-by-cell run
STEP = {("ABCDEF"[i], b): None if t[3 * b] == "-" else (int(t[3 * b]), 1 if t[3 * b + 1] == "R" else -1, t[3 * b + 2])
        for i, t in enumerate(M.split("_")) for b in (0, 1)}


def cells(ks):
    return "".join("1" * k + "0" for k in ks)


def spaced(ks):
    return " ".join("1" * k + "0" for k in ks)


def words(tape):
    s = "".join(map(str, tape)).rstrip("0")
    return [len(p) for p in s.split("0")]


def run(ks, opening):
    """From A at the left end of `ks` to the next visit there with the full prefix ('end', words behind the prefix), or,
    with `opening`, to the first time the words w^c have been crossed ('open', words left of the head)."""
    t = [0] * 600 + [int(c) for c in cells(ks)] + [0] * 60
    p, q, n, pre = 600, "A", 0, [int(c) for c in cells(PREFIX)]
    while True:
        if q == "A" and n and t[p:p + len(pre)] == pre and not any(t[p - 40:p]):
            return "end", words(t[p + len(pre):])
        a, d, q = STEP[q, t[p]]
        t[p] = a
        p, n = p + d, n + 1
        if opening and q == "B" and t[p - 3:p + 1] == [0, 1, 1, 0] and t[p + 1:p + D + 6] == [1] * (D + 5) \
                and not any(t[p + D + 6:]):
            return "open", words(t[t.index(1):p])


def holds(a, b):
    try:
        prove(M, "rule", a, b, rotate=True, count_first=True, max_seg=25)
        return True
    except ProofError:
        return False


def split(ks, word):
    """ks = front ++ word^n, n as large as possible."""
    n = len(ks)
    while n and ks[n - 1] == word:
        n -= 1
    return ks[:n], len(ks) - n


def first_block(ks):
    """ks = before ++ w^n ++ after for the first long block of words."""
    i = next(i for i in range(len(ks)) if ks[i:i + 8] == [6] * 8)
    n = next((j for j in range(i, len(ks)) if ks[j] != 6), len(ks)) - i
    return ks[:i], n, ks[i + n:]


CANON = f"0^inf A> {spaced(PREFIX)}"


def case(sep, r):
    front = [6] * K + sep + [0, 0]
    back = [6] * C + [0, 0, D]
    kind, ks = run(PREFIX + front + [96 + r] + back, True)               # u = 15
    ks = ks[:-3] if kind == "end" else ks[:-1]
    ks, nw = split(ks, 6)
    assert nw == C - 1
    ks, nx = split(ks, 5)
    pre, nk, junk = first_block(ks)
    cut, dk = nx - 15, nk - K

    def start(a):
        return f"{CANON} ({W})^k+{a} {spaced(sep)} 0 0 (111111)^u+1 {'1' * r} 0 ({W})^c+2 0 0 R"

    if kind == "end":
        a = next(a for a in range(1, 9) if a + dk >= 0 and holds(
            start(a), f"{CANON} ({W})^k+{a + dk} {spaced(junk)} ({X})^u+{cut} ({W})^c+1 0 0 1 1 1 1 1 R"))
        return "direct", (sep, r, a, a + dk, junk, cut)

    # the two closings, read off a longer run
    last = []
    for i in (0, 1):
        u = 16 + (16 + cut - i) % 2
        j = (u + cut - i) // 2
        _, out = run(PREFIX + front + [6 * (u + 1) + r] + back, False)
        ones = out[-1] - (D + 5 + 5 * j)
        assert out[-3:-1] == [0, 0]
        out, n = split(out[:-3], 6)
        head, gone, junk1 = first_block(out) if out else ([], None, [])
        last.append((None if gone is None else gone - K, junk1, n - (C - 1 + j) - (K if gone is None else 0), ones))
    for a in range(1, 9):
        b = a + dk
        if b < 0 or not holds(start(a), f"0^inf {spaced(pre)} ({W})^k+{b} {spaced(junk)} ({X})^u+{cut} ({W})^c+1 "
                                        "1 1 B> 0 1 1 1 1 1 R"):
            continue
        rows = []
        for i, (gone, junk1, more, ones) in enumerate(last):
            for need in range(1, 14):
                k1, n1 = (0, need + more + a) if gone is None else (a + gone, need + more)
                if k1 >= 0 and n1 >= 0 and holds(
                        f"0^inf {spaced(pre)} ({W})^k+{b} {spaced(junk)} {X * i} ({W})^n+{need} 1 1 B> 0 R",
                        f"{CANON} ({W})^k+{k1} {spaced(junk1)} ({W})^n+{n1} 0 0 {'1 ' * ones} R"):
                    rows.append((need, k1, junk1, n1, ones))
                    break
        if len(rows) == 2:
            return "ends", (sep, r, a, pre, b, junk, cut, rows[0], rows[1])
    raise SystemExit(f"no rule for {sep} {r}")


def main():
    rows = {"ends": [], "direct": []}
    for sep in ([4], [4, 4]):
        for i in range(3):
            for r in range(6):
                name, row = case(sep + [6] * i, r)
                rows[name].append(row)
                print(name, *row)
    lean = open(os.path.join(HERE, "..", "lean", "Ends.lean")).read()
    for name in rows:
        table = lean[lean.index(f"def {name} : List"):]
        table = re.sub(r"\(\d+, \d+\)", "", table[table.index(":=") + 2:table.index("⟩]")])
        # what is left are the numbers of the rows, in order
        ours = [int(v) for v in re.findall(r"\d+", str(rows[name]))]
        print(name, len(rows[name]), "rows:", "equal to" if ours == [int(v) for v in re.findall(r"\d+", table)]
              else "DIFFERENT FROM", "the Lean table")


if __name__ == "__main__":
    main()
