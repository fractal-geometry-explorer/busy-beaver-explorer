#!/usr/bin/env python3
"""Open holdouts that can halt only at one end of their tape, with certificates that Lean checks.

Each half tape is summarized, read from the blank far end toward the head, for example by its last K runs of equal cells; a run
length above a cap is lowered by a fixed step until it is not, so its remainder (often its parity) is kept.  From blank tape, all
situations (state, cell under the head, summary left, summary right) that can follow one another are collected.  Taking a
cell back from a summary allows every earlier summary that the search has met.  If every halt found this way has
at most N cells between the head and the blank tape on one side (N = 0: the side is all blank), a real halt has too.  `lean/BlankSide.lean` checks the closed sets again.

usage: python3 tools/haltside/blankside.py       (under a minute)
  writes holdouts/HALT_BLANK_SIDE.md and lean/BlankSideCerts.lean for the open holdouts not already in holdouts/HALT_SIDE.md
"""
import glob
import json
import os
import re
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.join(HERE, "..", "..", "holdouts")
LIMIT = 20000                      # situations
# How a half tape is summarized beyond the first `near` cells from its blank end (those are kept exactly), tried in this order:
#   ("runs", k, caps)     the last k runs, with cap and step for the lengths of runs of 1s and of runs of 0s
#   ("cells", k, p, q)    the last k cells, the length mod p and the number of 1s mod q
# A search over several hundred other choices found no further machine.
RULES = [("runs", 2, ((2, 2), (2, 1))), ("runs", 2, ((3, 2), (3, 1))), ("runs", 2, ((3, 3), (1, 1))),
         ("runs", 3, ((3, 2), (3, 1))), ("runs", 4, ((3, 2), (3, 1))), ("runs", 5, ((5, 2), (2, 2))),
         ("cells", 1, 1, 1), ("cells", 3, 1, 1), ("cells", 4, 1, 1), ("cells", 4, 4, 2)]
NEAR = (0, 1, 3, 5)
BLANK = ()                         # the summary of a blank half tape


def far(q, b, rule):
    """The summary of a longer half tape after one more cell `b`; `None` as last entry marks the blank tape behind the runs."""
    if rule[0] == "cells":
        _, k, p, ones = rule
        last, n, c = q if q else ("", 0, 0)
        return (last + str(b))[-k:].lstrip("0") or "0", (n + 1) % p, (c + b) % ones
    _, k, caps = rule
    if q == BLANK:
        return (b, 1), None
    if q[0][0] == b:
        n = q[0][1] + 1
        cap, step = caps[1 - b]
        return ((b, n - step if n > cap else n),) + q[1:]
    return (((b, 1),) + q)[:k]


def push(q, b, rule, near):
    """The summary after one more cell `b`; a word of at most `near` cells (nearest last) is kept as it is."""
    if q == BLANK and b == 0:
        return BLANK
    if q == BLANK or q[0] == "word":
        word = (q[1] if q else "") + str(b)
        if len(word) <= near:
            return "word", word
        q = BLANK
        for c in word:
            q = far(q, int(c), rule)
        return q
    return far(q, b, rule)


def closure(tm, rule, near):
    """(number of situations, sides that end within `near` cells at a halt, left and right automaton), or None."""
    preds, waits = (defaultdict(set), defaultdict(set)), (defaultdict(set), defaultdict(set))
    for side in (0, 1):
        preds[side][BLANK].add((BLANK, 0))
    seen, todo, sides = set(), [], set()

    def add(s, h, q):
        if (s, h, q) not in seen:
            seen.add((s, h, q))
            todo.append((s, h, q))

    def arrive(side, s, kept, before):
        q, h = before
        add(s, h, (q, kept) if side == 0 else (kept, q))

    add(0, 0, (BLANK, BLANK))
    while todo:
        s, h, q = todo.pop()
        if tm[s][h] is None:
            ends = [i for i in (0, 1) if q[i] == BLANK or q[i][0] == "word"]
            if not ends:
                return None
            sides.add("LR"[ends[0]])
            continue
        w, side, t = tm[s][h]      # side 0: the head moves left, takes a cell from there and leaves `w` on the right
        kept = push(q[1 - side], w, rule, near)
        edge = (q[1 - side], w)
        if edge not in preds[1 - side][kept]:
            preds[1 - side][kept].add(edge)
            for t2, kept2 in list(waits[1 - side][kept]):
                arrive(1 - side, t2, kept2, edge)
        waits[side][q[side]].add((t, kept))
        for before in list(preds[side][q[side]]):
            arrive(side, t, kept, before)
        if len(seen) > LIMIT:
            return None
    return len(seen), sorted(sides), [table(p) for p in preds]


def table(preds):
    """The automaton of one side as text: next state of q on b at 2 q + b, state 0 blank, and its number of states.  Only the steps that
    the search has met on this side are kept; all others lead to the last state, which is never left.  Then the states of
    the words that are kept exactly, with their lengths."""
    step = {edge: q for q, edges in preds.items() for edge in edges}
    num = {q: i for i, q in enumerate(dict.fromkeys([BLANK] + [q for q, _ in step] + list(step.values())))}
    dead = len(num)
    cells = [num.get(step.get((q, b)), dead) for q in num for b in (0, 1)]
    short = [(num[q], len(q[1])) for q in num if q and q[0] == "word"]
    return dead + 1, " ".join(map(str, cells + [dead, dead])), short


def parse(m):
    return [[None if t[0] == "-" else (int(t[0]), int(t[1] == "R"), ord(t[2]) - 65) for t in (w[:3], w[3:])]
            for w in m.split("_")]


def search(m):
    tm = parse(m)
    for near in NEAR:
        for rule in RULES:
            r = closure(tm, rule, near)
            if r:
                return near, rule, *r
    return None


def describe(rule):
    if rule[0] == "cells":
        _, k, p, ones = rule
        return f"last {k} cells" + (f", length mod {p}, ones mod {ones}" if p > 1 else "")
    _, k, caps = rule
    return f"{k} runs, 1s {caps[0][0]}/{caps[0][1]}, 0s {caps[1][0]}/{caps[1][1]}"


def main():
    known = set(re.findall(r"`([01-][^`|]{40})`", open(os.path.join(HOLD, "HALT_SIDE.md")).read()))
    status = {}
    for f in glob.glob(os.path.join(HOLD, "1RB*", "status.json")):
        d = json.load(open(f))
        if d.get("decision") == "open":
            status[d["machine"]] = d.get("halting_odds", {}).get("outlook", "unknown")
    found = [(m, *r) for m in sorted(status) if m not in known for r in [search(m)] if r]
    found.sort(key=lambda x: x[1])
    names = {"L": "left", "R": "right"}
    rows = "\n".join(
        f"| `{m}` | {' or '.join(names[x] for x in sides)} | {near} | {describe(rule)} | {autos[0][0]}, {autos[1][0]} | {size:,} | {status[m]} |"
        for m, near, rule, size, sides, autos in found)
    text = open(os.path.join(HERE, "blankside.md.in")).read()
    for key, n in (("OPEN", len(status)), ("PASS", len(found)), ("KNOWN", len(known & set(status))),
                   ("BLANK", sum(x[1] == 0 for x in found))):
        text = text.replace(f"@{key}@", str(n))
    open(os.path.join(HOLD, "HALT_BLANK_SIDE.md"), "w").write(text.replace("@ROWS@", rows))
    certs = ",\n   ".join(
        f'⟨"{m}", {near}, {str("L" in sides).lower()}, {str("R" in sides).lower()},\n    "{autos[0][1]}", {autos[0][2]},\n    "{autos[1][1]}", {autos[1][2]}⟩'
        for m, near, _, _, sides, autos in found)
    open(os.path.join(HERE, "lean", "BlankSideCerts.lean"), "w").write(f"""import BlankSide

/-! The {len(found)} certificates written by `tools/haltside/blankside.py`; the theorem is in `BlankSideProof.lean`. -/

namespace BlankSide

/-- Machine, number of cells, sides (left, right), and for the left and the right half tape the automaton that reads it from its blank
end and the states of its words of at most that many cells, with their lengths. -/
def certs : List Cert :=
  [{certs}]

end BlankSide
""")
    print(len(status), "open machines,", len(found), "found")


if __name__ == "__main__":
    main()
