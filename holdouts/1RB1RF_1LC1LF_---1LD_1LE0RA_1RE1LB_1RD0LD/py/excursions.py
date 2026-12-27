"""Excursions of every size: what lean/Excursion.lean proves, tried on the plain machine, and which other sizes halt.

The tape is a list of digits (runs of 1s separated by single 0s); the head starts in state F on the blank cell left of it.

usage: python3 excursions.py check    the resets and the halting excursions of lean/Excursion.lean, step by step
       python3 excursions.py law      2^n 1 2^x d 2^80 7 for d = 3 and d = 6: every n that halts before the head is back
"""
import sys

MACHINE = "1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD"
TABLE = [(g[k:k + 3]) for g in MACHINE.split("_") for k in (0, 3)]
WRITE = [int(t[0] == "1") for t in TABLE]
MOVE = [1 if t[1] == "R" else -1 for t in TABLE]
NEXT = [ord(t[2]) - 65 if t[2] != "-" else None for t in TABLE]


def run(digits, room):
    """("halt", steps) or ("back", steps, digits) when the head next stands in state F on a cell left of the whole tape"""
    cells = []
    for d in digits:
        cells += [1] * d + [0]
    tape = [0] * room + [0] + cells + [0] * 8
    pos = left = room                                        # everything up to `left` is blank
    state, steps = 5, 0
    while True:
        k = 2 * state + tape[pos]
        if NEXT[k] is None:
            return "halt", steps
        tape[pos] = WRITE[k]
        pos += MOVE[k]
        state = NEXT[k]
        steps += 1
        if pos < left:
            left = pos
            if state == 5 and tape[pos] == 0:
                return "back", steps, [len(b) for b in "".join(map(str, tape[pos + 1:])).rstrip("0").split("0")]


def signal(n, x, d, y, end=()):
    return [2] * n + [1] + [2] * x + [d] + [2] * y + list(end)


def check():
    for b in range(25):
        got = run([2] * (4 * b + 3) + [1] + [2] * b + [1], 40 * b + 200)
        assert got[0] == "back" and got[2] == [2] * (5 * b + 5), (b, got)
    print("2^(4b+3) 1 2^b 1 becomes 2^(5b+5) for b = 0 ... 24")
    tried = 0
    for x in range(13):
        for d, n, need in ((3, 4 * x + 8 - x % 2, 5 * x + 7 + x % 2), (6, 4 * x + 9 + x % 2, 5 * x + 11 - x % 2)):
            for y in (need // 4 + 1, need // 4 + 2, need // 4 + 9):
                assert run(signal(n, x, d, y, (1, 4)), 60 * x + 400)[0] == "halt", (n, x, d, y)
                tried += 1
    print(f"the four halting kinds: {tried} tapes, all halt")


def law():
    for d in (3, 6):
        for x in range(6, 12):
            halts = [n for n in range(1, 4 * x + 40) if run(signal(n, x, d, 80, (7,)), 2000)[0] == "halt"]
            print(f"d = {d}, x = {x}: n - 4x = {[n - 4 * x for n in halts]}")


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        check()
    elif sys.argv[1:] == ["law"]:
        law()
    else:
        sys.exit(__doc__)
