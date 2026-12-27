"""Plays one round on the tapes in broken28.txt with a plain simulator and lists the words of rules28.txt that occur.

Usage: python3 check_broken.py [PIECES]   PIECES: list from windows.cpp (S_40.txt); then every piece of the tape is looked up in it.
"""
import os
import sys

MACHINE = "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA"
Z = 40
HERE = os.path.dirname(os.path.abspath(__file__))


def lines(name):
    with open(os.path.join(HERE, name)) as f:
        return [s.split() for s in f if s.strip()]


def play(tape):
    """Return (next beginning or None after a halt, steps, states at each border) for one round from the slow edge."""
    cells = {i: int(c) for i, c in enumerate(tape)}
    pos, state, left, steps, words = -1, "E", -1, 0, {}
    while True:
        k = (ord(state) - 65) * 7 + 3 * cells.get(pos, 0)
        write, move, state = MACHINE[k:k + 3]
        if write == "-":
            return None, steps, words
        cells[pos] = int(write)
        new = pos + (1 if move == "R" else -1)
        words.setdefault(max(pos, new), []).append(state)
        pos, steps = new, steps + 1
        if pos < left:
            left = pos
            if state == "E":
                return "".join(str(cells.get(left + 1 + i, 0)) for i in range(Z)), steps, words


rules = [r[-1] for r in lines("rules28.txt")]
pieces = {s.split()[-1] for s in open(sys.argv[1])} if len(sys.argv) > 1 else None
for (tape,) in lines("broken28.txt"):
    begin, steps, words = play(tape)
    print(f"tape of {len(tape)} cells, {steps} steps, next beginning {'halt' if begin is None else begin}")
    if pieces:
        m = len(next(iter(pieces)))
        padded = tape + "0" * m
        print(f"  all pieces of {m} cells in the list:", all(padded[i:i + m] in pieces for i in range(len(tape))))
    for r in rules:
        for cut in sorted(c for c in words if c >= Z):
            w = "".join(words[cut])
            if any(w.startswith(r, i) for i in range(0, len(w), 2)):
                print(f"  {r} occurs at cut {cut}")
                break
