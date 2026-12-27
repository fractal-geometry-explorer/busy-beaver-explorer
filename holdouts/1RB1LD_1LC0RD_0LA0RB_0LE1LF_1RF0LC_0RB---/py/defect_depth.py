"""How far does a defect travel left before two base-3 digits absorb it?

For each move of the right end: the word of digits just before it and just after the defect is absorbed are compared from the left.
Printed: how many base-3 digits T lie right of the first place that changed, and how many T the tape has.

usage: python3 defect_depth.py SECONDS [twin]
"""
import sys
import time

import twin_turns as t


def left(cells):
    """Passed digits left of the head as a word in b, T (left to right), and the number of cells left over."""
    s, out, i = "".join(reversed(cells[:-1])), [], 0
    while i < len(s):
        k = next((k for k, p in enumerate(t.PASSED) if s.startswith(p, i)), None)
        if k is None:
            break
        out.append("T" if k else "b")
        i += len(t.PASSED[k])
    return "".join(reversed(out)), len(s) - i


def right(cells):
    """Digits right of the head up to the blank tape, or None if there is anything else."""
    s, out, i = "".join(reversed(cells)).rstrip("0"), [], 0
    while i < len(s):
        w = s[i:i + 4].ljust(4, "0")
        if w == "1011":
            out.append("T")
            i += 3
        elif w in ("1010", "1000"):
            out.append("b")
            i += 4
        else:
            return None
    return "".join(out)


def main(seconds, machine):
    a, before, depth, end = t.Run(machine), None, [], time.time() + seconds
    while time.time() < end:
        if a.q == a.go and a.l and a.l[-1] == "0":
            word, over = left(a.l)
            if over <= 1 and "1" not in a.r:
                before = word
            elif over <= 1 and before:
                rest = right(a.r)
                if rest is not None and (word + rest).count("T") == before.count("T") - 2:
                    i = next(i for i, (x, y) in enumerate(zip(before, word + rest)) if x != y)
                    depth.append((before[i:].count("T"), before.count("T")))
                    before = None
        a.move()
    late = [d for d, n in depth if n > 60]
    print(f"{len(depth)} defects, the tape grew to {depth[-1][1]} T")
    print(f"T passed or changed, once the tape has over 60 T: mean {sum(late) / len(late):.1f}, most {max(late)}")
    print("more than k:", ", ".join(f"{k}: {sum(d > k for d in late)}" for k in (10, 20, 30, 35, 40, 45, 50)))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(float(sys.argv[1]), t.TWIN if sys.argv[2:] == ["twin"] else t.THIS)
