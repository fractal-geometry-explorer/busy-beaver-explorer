"""One full sweep of 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC as a map on block lengths, checked against the machine.

A word is the list of the odd blocks of 1s, single 0s between them, on the tape A>0 1 1 0 word.  The map is proved for every
word in lean/Blocks.lean (sweep_run); this script measures what the proof does not say: how often an empty stack halts.

  python3 py/blocks.py
"""
import collections
import random

M = "1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC"
TR = {}
for i, part in enumerate(M.split("_")):
    for b in (0, 1):
        t = part[3 * b:3 * b + 3]
        TR["ABCDEF"[i], b] = None if t == "---" else (int(t[0]), 1 if t[1] == "R" else -1, t[2])


def block_sweep(word):
    """The next word, or None if the stack runs empty."""
    T = 0
    while T < len(word) and word[-1 - T] == 1:
        T += 1
    # going right: a row of single 1s becomes one block, a block 2m+1 becomes m-1 single 1s
    done, row = [], 1
    for b in word[:len(word) - T]:
        if b == 1:
            row += 1
        else:
            done += [2 * row + 1] + [1] * ((b - 1) // 2 - 1)
            row = 1
    # going left: blocks from right to left, in turn merging and pushing on a stack
    stack, merge = [1] * (T + 2), True
    for r in reversed(done):
        q = (r - 1) // 2
        if merge:
            if len(stack) < q + 1:
                return None
            stack.append(r + 1 + sum(stack.pop() + 1 for _ in range(q + 1)))
        else:
            stack[-1] -= 1
            stack += [1] * (q + 1)
        merge = not merge
    if not merge:
        stack[-1] += 1
    return stack[::-1]


def cell_sweep(word, limit=10**6):
    """The machine itself, cell by cell, from A>0 1 1 0 word to the next tape of that form at a new left end."""
    tape = collections.defaultdict(int)
    for i, c in enumerate("0".join("1" * b for b in [2] + list(word))):
        tape[i + 1] = int(c)
    s, p, lo = "A", 0, 0
    for _ in range(limit):
        t = TR[s, tape[p]]
        if t is None:
            return "HALT"
        tape[p], d, s = t
        p += d
        if p < lo:
            lo = p
            if s == "A" and (tape[p + 1], tape[p + 2], tape[p + 3]) == (1, 1, 0):
                hi = max(i for i in tape if tape[i])
                return [len(x) for x in "".join(str(tape[i]) for i in range(p + 4, hi + 1)).split("0")]
    return "LONG"


def main():
    w, n = [1, 1, 7, 7, 7, 1], 0
    while n < 300:
        v = block_sweep(w)
        assert v == cell_sweep(w), w
        w, n = v, n + 1
    print("real run: map and machine agree in", n, "sweeps")
    rnd, seen = random.Random(5), collections.Counter()
    for _ in range(20000):
        x = [rnd.choice([1, 1, 1, 3, 3, 5, 7, 9, 15]) for _ in range(rnd.randrange(1, 14))] + [1] * rnd.randrange(0, 6)
        y, z = block_sweep(x), cell_sweep(x)
        if y is not None:
            assert y == z, x
            seen["stack not empty: agree"] += 1
        else:
            seen["stack empty: " + ("halts" if z == "HALT" else "goes on")] += 1
    print("random words:", dict(seen))
    for T in range(1, 60):
        assert cell_sweep([3] + [1] * (T + 2) + [3] + [1] * T) == "HALT"
    print("3 1^(T+2) 3 1^T halts for T = 1..59")


main()
