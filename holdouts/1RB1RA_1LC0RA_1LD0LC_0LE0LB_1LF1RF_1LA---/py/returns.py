"""What can come back from a tape of which only the first cells are known, and what 37 arrivals can cost.

usage: python3 py/returns.py           writes lean/ReturnData.lean (checked by lean/check.sh); a few seconds
       python3 py/returns.py stats     sizes only

Same method as in the folder of 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA.
Claims.  A claim (s, w, g) lists every way the head can come back past the cell g, when it starts in state s on a tape
that begins with the cells w: pairs (state, first cells of the tape from g's place on).  Exact running from the known
cells; where the head walks out of them, the claims themselves say how it can come back, so the lists are the least
fixed point.  Known cells are cut at KEEP[state] cells, which only makes the lists more general.  Lean checks every
claim (`Return.lean`), so nothing here is trusted.

Game.  The ray arrives 37 times per 32-sweep cycle at the tape behind the third long stretch (in state QS[i], from
`py/cycle32.py`).  Three pairs left of the arrival point every return is the leftward ray; it costs 2 pairs less the number
of pairs 10 standing right behind it.  For each arrival, parity of the number of pairs and first cells of the tape behind
them the table holds LOW + the least change of that number so far, from an unknown tape on.  The cycle adds 12 pairs.  Lean
checks that the table is closed (`good00` to `good36`, `Forever.lean`).
"""
import os
import sys
from collections import defaultdict, deque

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = os.path.basename(os.path.dirname(HERE))
ST = "ABCDEF"
T = {}                              # table of the mirror image (`lean/Mirror.lean`)
for _s, _row in enumerate(NAME.translate(str.maketrans("LR", "RL")).split("_")):
    for _b in "01":
        _t = _row[3 * int(_b):3 * int(_b) + 3]
        T[(_s, _b)] = None if _t[2] == "-" else (_t[0], _t[1] == "R", ord(_t[2]) - 65)
KEEP = [12] * 6     # cells kept per state
KEEP_TAPE = 40                      # cells kept of the tape behind the block
SIX = "101010"                      # three crossed pairs, nearest cell first
QS = "CCDCCCCCDCCCDCCDDDCDDCDDCDDCDDCDDDCCC"
GAIN = 12                           # pairs added per cycle
LOW = 14


def merge(pairs):
    """Drop what a shorter word covers; join two words that differ in their last cell only."""
    res, change = set(pairs), True
    while change:
        change = False
        for s, w in sorted(res, key=lambda x: (-len(x[1]), x)):
            if (s, w) not in res:
                continue
            twin = (s, w[:-1] + ("1" if w[-1:] == "0" else "0"))
            if any((s, w[:i]) in res for i in range(len(w))):
                res.discard((s, w))
                change = True
            elif w and twin in res:
                res -= {(s, w), twin}
                res.add((s, w[:-1]))
                change = True
    return res


class Claims:
    def __init__(self):
        self.claim, self.users, self.work, self.runs = {}, defaultdict(set), [], {}

    def need(self, k, user=None):
        if k not in self.claim:
            self.claim[k] = frozenset()
            self.work.append(k)
        if user is not None:
            self.users[k].add(user)
        return self.claim[k]

    def run(self, s, w, g):
        """Exact run from the known cells: ('pop', state, cells), ('ask', state, cells on the left) or None (halt)."""
        key = (s, w, g)
        if key not in self.runs:
            left, right, res = [g], list(w[::-1]), None
            while True:
                if not right:
                    res = ("ask", s, "".join(left))
                    break
                t = T[(s, right[-1])]
                if t is None:
                    break
                s = t[2]
                if t[1]:
                    left.append(t[0])
                    right.pop()
                else:
                    right[-1] = t[0]
                    right.append(left.pop())
                    if not left:
                        res = ("pop", s, "".join(right[::-1]))
                        break
            self.runs[key] = res
        return self.runs[key]

    def past(self, cur, cells, user):
        """All returns past the cells, one after the other, as far as known; `user` is run again when they change."""
        for g in cells:
            cur = set().union(*[self.need((s, w, g), user) for s, w in cur])
        return cur

    def solve(self):
        while self.work:
            k = self.work.pop()
            s, w, g = k
            res = set(self.claim[k])
            for w0 in [w] if w else ["0", "1"]:
                r = self.run(s, w0, g)
                if r and r[0] == "pop":
                    res.add((r[1], r[2][:KEEP[r[1]]]))
                elif r:
                    res |= self.past({(r[1], "")}, r[2][::-1], k)
            new = frozenset(merge(res))
            if new != self.claim[k]:
                self.claim[k] = new
                self.work.extend(self.users[k])


def arrival(claims, memo, s, tape):
    """(cost in pairs, tape behind them) for every return of an arrival in state s."""
    if (s, tape) not in memo:
        cur = {(s, tape)}
        for g in SIX:
            for s1, w1 in cur:
                claims.need((s1, w1, g))
            claims.solve()
            cur = set().union(*[claims.claim[(s1, w1, g)] for s1, w1 in cur])
        out = set()
        for s1, w in cur:
            assert ST[s1] == "A" and w[:2] == "00", "not the leftward ray"
            w, cost = w[2:], 2
            while w[:2] == "10":
                w, cost = w[2:], cost - 1
            out.add((cost, w[:KEEP_TAPE]))
        memo[(s, tape)] = out
    return memo[(s, tape)]


def game(claims):
    """(arrival, parity, first cells) -> least change of the number of pairs since the start."""
    val = {(0, p, ""): 0 for p in (0, 1)}
    todo, memo = deque(val), {}
    while todo:
        n = todo.popleft()
        i, p, tape = n
        s = 3 if (QS[i] == "D") ^ p else 2
        for cost, tape2 in arrival(claims, memo, s, tape):
            m = ((i + 1) % len(QS), (p + cost) % 2, tape2)
            v = val[n] - cost + (GAIN if i == len(QS) - 1 else 0)
            if v < val.get(m, 1000):
                assert v > -100, "the cost has no bound"
                val[m] = v
                if m not in todo:
                    todo.append(m)
    return val


def num(w):
    return int("1" + w[::-1], 2)


def trie(items, leaf):
    root = [None, None, None]
    for w, v in items.items():
        n = root
        for c in w:
            if n[1 + int(c)] is None:
                n[1 + int(c)] = [None, None, None]
            n = n[1 + int(c)]
        n[0] = v

    def out(n):
        if n is None:
            return "e"
        if n[1] is None and n[2] is None:
            return f"(l {leaf(n[0])})"
        if n[0] is None:
            return f"(m {out(n[1])} {out(n[2])})"
        return f"(n {leaf(n[0])} {out(n[1])} {out(n[2])})"
    return out(root) if items else "e"


def pairs(v):
    return "[" + ", ".join(f"(.{ST[s]}, {num(w)})" for s, w in sorted(v)) + "]"


HEAD = """import Return

/-! # Tables: what can come back from a partly known tape, and what the arrivals can cost

`T s g` at the cells w: every way the head can come back past the cell g from state s on a tape beginning with w, as pairs
(state, first cells from g's place on; a number, see `bits`).  Checked claim by claim (`cA0` to `cF1`), so by `sound` it
holds for every tape.  `P i p` at the cells X: 14 plus the least change of the number of pairs before arrival i of the
32-sweep cycle, when that number has parity p and the tape behind the pairs begins with X (used in `Forever.lean`).

Generated by `py/returns.py`; do not edit by hand. -/

namespace H25733m

abbrev e {α : Type} : Trie α := .nil
abbrev n {α : Type} (v : α) (f t : Trie α) : Trie α := .node (some v) f t
abbrev m {α : Type} (f t : Trie α) : Trie α := .node none f t
abbrev l {α : Type} (v : α) : Trie α := .node (some v) .nil .nil
"""


def main():
    claims = Claims()
    val = game(claims)
    print(f"{len(claims.claim)} claims with {sum(map(len, claims.claim.values()))} returns; "
          f"{len(val)} entries for the cost, least change {min(val.values())}")
    if sys.argv[1:] == ["stats"]:
        return
    bools = (("0", "false"), ("1", "true"))
    o = [HEAD]
    for q in range(6):
        for b, _ in bools:
            t = {w: v for (s, w, g), v in claims.claim.items() if s == q and g == b}
            o.append(f"def t{ST[q]}{b} : Trie Rs :=\n  {trie(t, pairs)}\n")
    o.append("def T : Tbl\n" + "".join(f"  | .{q}, {y} => t{q}{b}\n" for q in ST for b, y in bools))
    for i in range(len(QS)):
        for p in (0, 1):
            t = {w: v + LOW for (i1, p1, w), v in val.items() if (i1, p1) == (i, p)}
            o.append(f"def p{i:02d}{p} : Trie Nat :=\n  {trie(t, str)}\n")
    o.append("def P : Nat → Bool → Trie Nat\n"
             + "".join(f"  | {i}, {y} => p{i:02d}{b}\n" for i in range(len(QS)) for b, y in bools) + "  | _, _ => e\n")
    for q in ST:
        for b, y in bools:
            o.append(f"theorem c{q}{b} : (T .{q} {y}).all (chk T .{q} {y}) [] = true := by decide +kernel\n")
    o.append("end H25733m\n")
    with open(os.path.join(HERE, "..", "lean", "ReturnData.lean"), "w") as f:
        f.write("\n".join(o))


if __name__ == "__main__" and os.environ.get("PYTHONHASHSEED") != "0":
    os.environ["PYTHONHASHSEED"] = "0"      # sets in a fixed order, so that every run writes the same file
    os.execv(sys.executable, [sys.executable] + sys.argv)

if __name__ == "__main__":
    main()
