#!/usr/bin/env python3
"""The pattern and the contacts of lean/Contact.lean in Python, tested with the plain rules of lists.py.

usage: contact.py       random stages with the pattern: one rule keeps it unless there is a contact; then the contacts of both holdouts in 3,000 rules
"""
import random

from lists import Halt, rule


# Lists here have the entry next to the head first.
def hd(a):
    return a[0] if a else 0


def blank(a):
    return not any(a)


def bad(a):
    return hd(a) % 6 == 3 if blank(a[1:]) else hd(a) % 2 == 0


def low(a):
    if not a:
        return True
    u, t = a[0], a[1:]
    if blank(t):
        return u % 3 != 2
    return u % 3 == 1 and low(t) and (u == 1 or not bad(t))


def top(h, t, z):
    if blank(t):
        return h % 3 != 0 or (h % 2 == 0 and z)
    return low(t) and (h % 3 == 2 or (h % 6 == 1 and z))


def mid(S):
    if hd(S) != 2 or len(S) < 2:
        return False
    m, t = S[1], S[2:]
    return m % 3 != 2 if blank(t) else m % 3 == 1 and low(t)


def inv(q, S, V):
    if q == "B":
        return hd(S) > 0 and (top(hd(S), S[1:], hd(V) == 0) or (hd(V) == 0 and mid(S)))
    return top(hd(S), S[1:], True) or mid(S) or (hd(V) == 0 and low(S))


def contact(q, S, V):
    return q == "B" and hd(V) >= 2 and hd(S) > 2 and bad(S[1:])


def step(q, S, V):
    s, v = S[::-1], V[::-1]
    q = rule(q, s, v)
    return q, s[::-1], v[::-1]


def main():
    random.seed(3)
    kept = contacts = 0
    for _ in range(400000):
        s = random.choice("BC"), [random.choice((0, 1, 1, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 13)) for _ in range(random.randint(0, 5))], \
            [random.choice((0, 0, 1, 2, 3, 5)) for _ in range(random.randint(0, 3))]
        if not inv(*s):
            continue
        if contact(*s):
            contacts += 1
            continue
        try:
            assert inv(*step(*s)), s
        except Halt:
            raise AssertionError(s)
        kept += 1
    print(f"{kept} random stages with the pattern keep it for one rule; {contacts} more are contacts")
    for start in (1, 2):
        s, found, last = ("B", [start], []), [], 0
        for i in range(3000):
            if contact(*s):
                found.append((i, s[1][0], s[1][1]))
            if not inv(*s):
                last = i
            s = step(*s)
        print(f"start {start}: contacts (rule, first run, run below) {found}; pattern last absent at rule {last}")


if __name__ == "__main__":
    main()
