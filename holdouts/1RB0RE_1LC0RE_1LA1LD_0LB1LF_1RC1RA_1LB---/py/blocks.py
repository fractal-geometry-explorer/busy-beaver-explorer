"""Check the drain step of lean/Drain.lean against the raw run of 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---.

At each visit of the right end with the tape ending in `0011` and the head in B on the blank cell after it, the
tape is read as blocks `(01)^b` separated by single cells.  The drain step applies when, counted from the right,
the blocks are odd up to a first even block, all of them have at least 2 copies, the block left of the even one has
at least 1, and the separators between them are 0: then that block loses one copy and the last block gains three.
Prints how many visits follow it, how many are other events, and any visit where it applies but fails.

usage: python3 blocks.py STEPS        (3e7 steps: about two minutes)
"""
import sys

M = "1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---"
TR = {}
for q in range(6):
    for b in range(2):
        p = M[q * 7 + b * 3:q * 7 + b * 3 + 3]
        TR[q, b] = None if p[0] == '-' else (int(p[0]), 1 if p[1] == 'R' else -1, ord(p[2]) - 65)


def parse(s):
    """`s` without the end marker -> (blocks, separators) read from the right; the leftmost entry of blocks may be
    a partial read of the prefix and is never used by the rule."""
    blocks, seps, i = [], [], len(s)
    while True:
        n = 0
        while i >= 2 and s[i - 2:i] == "01":
            n += 1
            i -= 2
        blocks.append(n)
        if i <= 0:
            break
        seps.append(s[i - 1])
        i -= 1
    return blocks, seps  # nearest the right end first


def rule(blocks, seps):
    """The proved step on a right-to-left reading, or None if it does not apply."""
    j = 0
    while j < len(blocks) and blocks[j] % 2 == 1:
        j += 1
    if j + 1 >= len(blocks) - 1:        # the drained block must be a whole block, not the prefix
        return None
    if any(b < 2 for b in blocks[:j + 1]) or blocks[j + 1] < 1 or any(c != "0" for c in seps[:j + 1]):
        return None
    out = list(blocks)
    out[j + 1] -= 1
    out[0] += 3
    return out, seps


def main():
    steps = int(float(sys.argv[1]))
    t = [0] * 400000
    pos = hi = 200000
    q = 0
    prev = None
    ok = other = bad = 0
    for n in range(steps):
        x = TR[q, t[pos]]
        if x is None:
            print("HALT", n)
            break
        t[pos], pos, q = x[0], pos + x[1], x[2]
        if pos > hi:
            hi = pos
            if q == 1 and t[pos - 4:pos] == [0, 0, 1, 1]:
                s = "".join(map(str, t[:pos - 4])).lstrip("0")
                cur = parse(s)
                if prev is not None:
                    want = rule(*prev)
                    if want is None:
                        other += 1
                    elif want == cur:
                        ok += 1
                    else:
                        bad += 1
                        print("MISMATCH", prev, cur)
                prev = cur
    print(f"visits following the drain step: {ok}; other events: {other}; mismatches: {bad}")
    print("last list (right to left):", prev[0])


if __name__ == "__main__":
    main()
