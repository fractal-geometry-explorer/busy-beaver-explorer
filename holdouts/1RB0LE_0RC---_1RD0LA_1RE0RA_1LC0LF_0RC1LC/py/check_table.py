#!/usr/bin/env python3
"""The rules proved in lean/Table.lean, read as a program and compared with the plain machine (c/bounce.c).

Every branch below is one theorem of lean/Table.lean, named in the comment.  A wall is the list of its blocks of 1s, left
to right, without the final `11` (lean: `atEnd`).  `run` follows the real run and counts the bounces that no proved rule
covers; `walls` does the same on random walls with up to three irregular blocks.  Any difference stops the program.

usage: python3 check_table.py run 28384        (about 80 s)
       python3 check_table.py walls 20000
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bsim import machine  # noqa: E402

used = collections.Counter()


def grow(T, n):
    """n more cells on the last block (lean: `ones n T`)"""
    return T[:-1] + [T[-1] + n] if T else [n]


def flip1(c, W):
    return W + [5] + [1] * (2 * c + 1)


def ret(T, c):
    """lean: `Ret T c o`; returns (form, Y) or None.  Forms D, B, M are outD, outB, outM."""
    T, todo = list(T), []                                    # the parts right of the turning point, each with the value it leaves behind
    while True:
        n = len(T)
        last, prev = (T[-1] if n else 0), (T[-2] if n > 1 else 0)
        if T == [1]:
            o, name = ("B", flip1(c, [1])), "ret_flip"
        elif T == [4]:
            o, name = ("B", [1, 1, 1, 6] + [1] * (2 * c + 1)), "ret_flip_block4"
        elif n == 2 and last == 1 and prev % 4 == 0:
            o, name = ("B", flip1(c, [1] * (prev // 2 + 1))), "ret_flip_block"
        elif T == [1, 1]:
            o, name = ("D", [4 * c + 4]), "ret_merge_blank"
        elif last == prev == 1:
            o, name = ("D", grow(T[:-2], 4 * c + 4)), "ret_merge"
        elif last % 4 == 1 and last > 1 and prev == 1:
            o, name = ("D", grow(T[:-2], 4) + [1] * (2 * (last // 4) - 1) + [4 * c + 1]), "ret_shift" if n > 2 else "ret_shift_blank"
        elif n == 4 and T[:2] == [1, 5] and prev % 4 == 2 and prev > 2 and last == 1:
            o, name = ("D", [1, 5, 1, 1] + ([1, 4 * c + 6] if prev == 6 else [2, prev - 9, 1, 4 * c + 5])), "ret_first_bare"
        elif last % 4 == 2 and n > 1:
            o, name = ("D", grow(T[:-1], 1) + [1] * (2 * (last // 4)) + [4 * c + 1]), "ret_marker"
        elif last == 1 and n > 3 and prev % 4 == 0 and T[-3] == 1:
            o, name = ("B", flip1(c, T[:-3] + [2] + [1] * (prev // 2))), "ret_flip_inner"
        elif last == 1 and n > 2 and prev % 4 == 1:
            todo.append(("value", c)); del T[-2:]; c = prev // 4 - 1; continue
        elif last % 4 == 1 and n > 2 and prev % 4 == 1 and prev > 1:
            todo.append(("push", last // 4 - 1, c)); del T[-2:]; c = prev // 4 - 1; continue
        elif last == 1 and n > 4 and prev % 4 == 2 and T[-3] == 1 and T[-4] % 4 == 1:
            todo.append(("marker", prev // 4, c)); c = T[-4] // 4; del T[-4:]; continue
        elif last == 1 and n > 3 and prev % 4 == 2 and T[-3] % 4 == 1 and T[-3] > 1:
            todo.append(("bare", prev // 4, c)); c = T[-3] // 4 - 1; del T[-3:]; continue
        else:
            return None
        break
    used[name] += 1
    while todo:
        o, name = out(o, todo.pop())
        if o is None:
            return None
        used[name] += 1
    return o


def out(o, part):
    (form, Y), (kind, *args) = o, part
    if kind == "value":
        c, = args
        if form == "D":
            Y += [1, 4 * c + 5]                  # in place, the wall can be long
            return o, "ret_value"
        if form == "B":
            Y += [5] + [1] * (2 * c + 1)
            return o, "ret_flip_value"
        return ("D", Y + [4 * c + 6]), "ret_marker_value"
    if kind == "push":
        b, c = args
        return (("D", Y + [1, 5] + [1] * (2 * b + 1) + [4 * c + 1]), "ret_push") if form == "D" else (None, "")
    s, c = args
    if kind == "bare":
        if form == "B":
            return (("D", Y + [4 * c + 4]), "ret_flip_bare") if s == 0 else (None, "")
        if form == "M":
            return None, ""
        o = ret(Y + [1], 0)
        if o is None:
            return None, ""
        used["ret_bare"] += 1
        form, Y = o
    if form == "D":
        Y = grow(Y, 4)
        if s >= 2:
            return ("B", flip1(c, Y + [1, 1, 1, 2] + [1] * (2 * s - 3))), "markD_two"
        if s == 1:
            return ("B", Y + [1, 1, 1, 6] + [1] * (2 * c + 1)), "markD_one"
        return (("D", Y + [1, 1, 2, 4 * c - 3]), "markD_zero") if c else (("M", Y + [1, 1, 1]), "markD_zero'")
    if form == "B":
        if s:
            return ("B", flip1(c, Y + [2] + [1] * (2 * s - 1))), "markB_succ"
        return ("B", Y + [6] + [1] * (2 * c + 1)), "markB_zero"
    return None, ""


def bounce(w):
    """The wall after one bounce by the proved rules, or None."""
    if len(w) > 3 and w[-2:] == [1, 2] and w[-3] % 4 == 1 and w[-3] > 1:
        o, tail, name = ret(w[:-3], w[-3] // 4), [1, 1], "bounce_turn"
        if o and o[0] != "D":
            return None
    elif len(w) > 1 and w[-1] % 4 == 1 and w[-1] > 1:
        o, tail, name = ret(w[:-1], w[-1] // 4 - 1), [], "bounce"
    elif w[-2:] == [1, 1]:
        used["end_step_row"] += 1
        return w[:-2] + [5]
    else:
        return None
    if o is None:
        return None
    used[name] += 1
    return o[1] + {"D": [1, 5], "B": [2], "M": [6]}[o[0]] + tail


def compare(w, start):
    p = bounce(list(w))
    st, m, steps, _ = machine(w, 8)
    if p is not None and p != m:
        sys.exit(f"DIFFERENT after {start}:\n wall    {w}\n rules   {p}\n machine {st} {m}")
    return p is not None, st, m


def main():
    N, bad = int(float(sys.argv[2])), []
    if sys.argv[1] == "run":
        w = [1, 1]                                # the right-end moment of step 26 and its successors, see bsim.py
        for n in range(1, N + 1):
            ok, st, m = compare(w, f"bounce {n}")
            if not ok:
                bad.append(n)
            w = m
        print(f"{N} bounces, {N - len(bad)} by proved rules, all equal; without a proved rule: {bad[:40]}")
    else:
        rnd, halts = random.Random(1), 0
        for i in range(N):
            w = [1]
            for _ in range(rnd.randint(2, 12)):
                w += [4 * rnd.choice([1, 1, 1, 2, 2, 3]) + 1, 1]
            w.pop()
            for _ in range(rnd.randint(0, 3)):
                w[rnd.randrange(len(w))] = rnd.choice([1, 1, 2, 4, 5, 6, 8, 9, 10, 13, 14])
            ok, st, m = compare(w, "a random wall")
            bad.append(w) if not ok else None
            halts += st == "halt"
        print(f"{N} walls, {N - len(bad)} by proved rules, all equal; {halts} walls halt, none of them has a proved rule")
        print("some walls without a proved rule:", *bad[:8], sep="\n  ")
    for k, v in sorted(used.items()):
        print(f"  {k:18} {v}")


if __name__ == "__main__":
    main()
