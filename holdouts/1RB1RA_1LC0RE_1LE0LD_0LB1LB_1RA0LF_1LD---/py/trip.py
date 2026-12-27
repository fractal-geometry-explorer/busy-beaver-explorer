#!/usr/bin/env python3
"""One trip of 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---.

A trip runs from one moment "state E on a new leftmost cell" to the next.  Its
effect on the tape is a finite letter-to-letter transducer: the states are the
crossing sequences at a cell border (the machine states at the successive
crossings, first one rightwards).

    trip.py table             what a trip does to each pair in front of which it turns
    trip.py list [n]          n trips of the real run, as pair lists
    trip.py halts             short walls on which a trip halts (about a minute)
    trip.py edges FILE        collect the transducer and write it for c/trips.cpp
    trip.py edges20 FILE      the transducer of all trips that cross no border more than
                              20 times, for c/pieces.cpp
    trip.py lean FILE         the same transducer as the Lean table lean/Table.lean
    trip.py start A|E|F FILE  the run from blank tape in that state after 10^4 steps,
                              as an input of c/trips.cpp

A tape is written as pairs a.b = 1^a (01)^b, separated by 00.
"""
import random
import re
import sys

MACHINE = "1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---"
E = 4
TABLE = {}
for state, row in enumerate(MACHINE.split("_")):
    for bit in (0, 1):
        cell = row[3 * bit:3 * bit + 3]
        if cell != "---":
            TABLE[state, bit] = (int(cell[0]), 1 if cell[1] == "R" else -1,
                                 "ABCDEF".index(cell[2]))

# How a trip starts and ends at the old left end: the crossing sequence there gives
# the new cells on the left and the steps spent outside.
LEFT_END = {(4, 1): ("011", 3), (4, 3): ("0110", 4), (4, 2): ("01", 2),
            (4, 5): ("01101", 5), (4, 4): ("0", 1)}


def tape_string(tape, lo, hi):
    return "".join(str(tape.get(j, 0)) for j in range(lo, hi + 1)).rstrip("0")


def trip(cells):
    """Run one trip on a tape string.  (new tape, crossings, raw tape), or None on a halt."""
    tape = dict(enumerate(map(int, cells)))
    head, state, left, crossings = 0, E, 0, {}
    while True:
        if (state, tape.get(head, 0)) not in TABLE:
            return None
        write, move, state = TABLE[state, tape.get(head, 0)]
        tape[head] = write
        crossings.setdefault(max(head, head + move), []).append(state)
        head += move
        if head < left:
            left = head
            if state == E:
                return tape_string(tape, left, max(tape)), crossings, tape


def start(state, min_steps):
    """The run from blank tape in `state`, at the first trip start after min_steps."""
    tape, head, left, right, steps = {}, 0, 0, 0, 0
    while True:
        write, move, state = TABLE[state, tape.get(head, 0)]
        tape[head] = write
        head += move
        steps += 1
        right = max(right, head)
        if head < left:
            left = head
            if state == E and steps >= min_steps:
                return steps, tape_string(tape, left, right)


def pairs(cells):
    out = []
    for group in cells[1:].split("00"):
        ones, zero_ones, tail = re.fullmatch(r"(1*)((?:01)*)(.*)", group).groups()
        out.append(f"{len(ones)}.{len(zero_ones) // 2}" + (f"+{tail}" if tail else ""))
    return " ".join(out)


def from_pairs(ps):
    return "0" + "00".join("1" * a + "01" * b for a, b in ps)


def print_table():
    front = [(2, 1), (4, 1), (4, 1), (6, 1)]
    for b in range(8):
        for a in (1, 2, 3, 4, 7, 8):
            row = []
            for ones in (7, 8):
                r = trip(from_pairs(front + [(a, b), (ones, 1), (5, 1), (6, 1)]))
                row.append(pairs(r[0]) if r else "HALT")
            print(f"2.1 4.1 4.1 6.1 {a}.{b} k.1 5.1 6.1   k=7: {row[0]}   k=8: {row[1]}")


def print_halts():
    """Walls of short groups between regular ones, each in 4 surroundings."""
    fronts = [[(2, 1)] + [(4, 1)] * 4, [(2, 1)] + [(4, 1)] * 3 + [(5, 1)]]
    backs = [[(4, 1)] * 4, [(5, 1)] * 4]

    def count(wall):
        return sum(trip(from_pairs(f + wall + e)) is None for f in fronts for e in backs)

    groups = [(a, b) for a in range(10) for b in range(6)]
    found = sum(count([g]) > 0 for g in groups)
    found += sum(count([g, h]) > 0 for g in groups for h in groups)
    print(f"walls of one or two groups that halt: {found}")
    small = [(1, 0), (2, 1)]
    for g in groups:
        for h in groups:
            n = sum(count([p, q, g, h]) for p in small for q in small)
            if n:
                print(f"two of 1.0, 2.1, then {g[0]}.{g[1]} {h[0]}.{h[1]}: {n} of 16 halt")


def trip_edges(cells):
    r = trip(cells)
    if r is None:
        return None
    new, crossings, tape = r
    edges, border, state = set(), 0, (E,) + tuple(crossings[0])
    while state:
        after = tuple(crossings.get(border + 1, ()))
        read = int(cells[border]) if border < len(cells) else 0
        edges.add((state, read, after, tape[border]))
        state, border = after, border + 1
    return edges, new


def collect():
    """Transducer edges seen on 700 trips of the run and on 4,000 random tapes."""
    edges = set()
    _, cells = start(0, 3000)
    for _ in range(700):
        new, cells = trip_edges(cells)
        edges |= new
    rng = random.Random(1)
    heads = ["011010011110100", "0110100111111", "01111", "0111101", "011010100111"]
    words = ["11010011", "1", "10", "0111", "0", "0100", "11111", "0011"]
    for _ in range(4000):
        cells = rng.choice(heads) + "".join(
            rng.choice(words) * rng.randint(1, 6) for _ in range(rng.randint(1, 12)))
        for _ in range(6):
            r = trip_edges(cells)
            if r is None:
                break
            edges |= r[0]
            cells = r[1]
    return edges


def full_table(limit=20):
    """All edges of trips that cross no cell border more than `limit` times."""
    returns = {new for _, move, new in TABLE.values() if move < 0}

    def through(left, read):
        """Follow the head on one cell; any state may come back from the right."""
        out, todo = set(), [(read, 1, (), left[0])]
        while todo:
            cell, i, right, state = todo.pop()
            if (state, cell) not in TABLE:
                continue
            cell, move, state = TABLE[state, cell]
            if move > 0:
                if len(right) < limit:
                    todo += [(cell, i, right + (state, r), r) for r in returns]
            elif i < len(left) and left[i] == state:
                if i == len(left) - 1:
                    out.add((right, cell))
                else:
                    todo.append((cell, i + 2, right, left[i + 1]))
        return out

    edges, seen = set(), set(LEFT_END)
    todo = list(LEFT_END)
    for left in todo:
        for read in (0, 1) if left else ():
            for right, write in through(left, read):
                edges.add((left, read, right, write))
                if right not in seen:
                    seen.add(right)
                    todo.append(right)
    good = {()}
    while True:
        more = {e[0] for e in edges if e[2] in good} - good
        if not more:
            return {e for e in edges if e[2] in good}
        good |= more


def write_edges(path, full=False):
    edges = sorted(collect())
    ids = {(): 0}
    if full:
        edges += sorted(full_table() - set(edges))
    for before, _, after, _ in edges:
        ids.setdefault(before, len(ids))
        ids.setdefault(after, len(ids))
    ends = [(ids[c], *v) for c, v in LEFT_END.items() if c in ids]
    with open(path, "w") as f:
        print(len(ids), 0, file=f)
        print(*(len(c) for c in ids), file=f)
        print(len(edges), file=f)
        for before, read, after, write in edges:
            print(ids[before], read, ids[after], write, file=f)
        print(len(ends), file=f)
        for row in ends:
            print(*row, file=f)
    print(f"{len(ids)} crossing sequences, {len(edges)} edges")


def write_lean(path):
    edges = sorted(collect())
    ids = {(): 0}
    for before, _, after, _ in edges:
        ids.setdefault(before, len(ids))
        ids.setdefault(after, len(ids))
    by = {}
    for before, read, after, write in edges:
        by.setdefault((ids[before], read), []).append((ids[after], write))
    for bit in (0, 1):
        by[0, bit] = [(0, bit)]

    def row(k):
        cells = ("[" + ", ".join(f"({q}, {str(bool(w)).lower()})" for q, w in by.get((k, b), [])) + "]"
                 for b in (0, 1))
        return "  (" + ", ".join(cells) + ")"

    seqs = ["  [" + ", ".join("." + "ABCDEF"[s] for s in c) + "]" for c in ids]
    ends = ", ".join(f"({ids[c]}, [{', '.join('true' if x == '1' else 'false' for x in p)}])"
                     for c, (p, _) in LEFT_END.items() if c in ids)
    with open(path, "w") as f:
        f.write(f"""import Machine

/-!
The trips of 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD--- as a finite transducer: the table.  Written by `py/trip.py lean`.

State `k` stands for the crossing sequence `seqs[k]`: the machine states at the successive crossings of a cell border,
starting with a crossing to the right.  `edges[k]` lists, for a cell that reads 0 and for a cell that reads 1, the states
possible at its right border, each with the symbol the cell holds after the trip.  State 0 is the empty sequence: the trip
turned before this border.  `ends` are the sequences possible at the left end, with the new cells a trip adds there.
Nothing is claimed here; `General.lean` checks every edge.
-/

namespace H152108
namespace General

def seqs : Array (List St) := #[
{("," + chr(10)).join(seqs)}]

def edges : Array (List (Nat × Bool) × List (Nat × Bool)) := #[
{("," + chr(10)).join(row(k) for k in range(len(ids)))}]

def ends : List (Nat × List Bool) := [{ends}]

end General
end H152108
""")


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    if what == "table":
        print_table()
    elif what == "halts":
        print_halts()
    elif what == "list":
        _, cells = start(0, 14000)
        for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 30):
            print(pairs(cells))
            cells = trip(cells)[0]
    elif what == "edges":
        write_edges(sys.argv[2])
    elif what == "edges20":
        write_edges(sys.argv[2], full=True)
    elif what == "lean":
        write_lean(sys.argv[2])
    elif what == "start":
        steps, cells = start("ABCDEF".index(sys.argv[2]), 10_000)
        with open(sys.argv[3], "w") as f:
            f.write(f"{steps} 0 1\n{cells} 1\n")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
