"""Sweep rules of 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE and a random test of a rule for the right half.

A configuration "at E" is the moment after the head turned at 00 on the right: state E on the first cell of L (read leftwards), and
R (read rightwards) starts with 101. sweep(L, R) is one left sweep and the right pass after it; None means that the machine halts.
Rule: written as distances between neighbouring 1s, R starts with 2, uses only 1, 2 and 3, and has no 1 directly after a 1 or a 3.
It is not (22)^n when L starts with 00. The test starts from tapes with distances 2 and 3 in L, and after every sweep it replaces R by
another tape that obeys the rule and has the same first J distances.   python3 sweep_rule.py [J] [SEED] [TAPES]
"""
import random
import sys


def sweep(L, R):
    L = list(L + "0000")
    st, i, out = "E", 0, []
    while True:
        if i + 3 > len(L):
            L += ["0"] * 4
        b = L[i]
        if st == "E":
            out.append("0")
            st = "B" if b == "1" else "C"
        elif st == "C":
            out.append("0")
            st = "D" if b == "1" else "F"
        elif st == "D":
            if b == "1":
                return None
            out.append("1")
            st = "E"
        elif st == "B":
            if b == "1":
                break
            out.append("1")
            st = "C"
        else:
            if b == "0":
                L[i + 1] = "1" if L[i + 1] == "0" else "0"
                break
            out.append("0")
        i += 1
    rest = "".join(L[i + 1:])
    R = "".join(reversed(out)) + R
    j, left = 0, []
    while True:
        if j + 3 > len(R):
            R += "0000"
        if R[j] == "1":
            left.append("0")
            j += 1
        elif R[j + 1] == "1":
            left.append("10")
            j += 2
        else:
            break
    L = "".join(left)[::-1] + "0" + rest
    return L[1:].rstrip("0"), ("101" + R[j + 2:]).rstrip("0")


def distances(tape):
    ones = [i for i, c in enumerate(tape) if c == "1"]
    return [b - a for a, b in zip(ones, ones[1:])]


def tape(ds):
    return "1" + "".join("0" * (d - 1) + "1" for d in ds)


def obeys(L, R):
    d = distances(R)
    if not d or d[0] != 2 or max(d) > 3 or any(b == 1 and a != 2 for a, b in zip(d, d[1:])):
        return False
    return not (L.startswith("001") and set(d) == {2} and len(d) % 2 == 0)


def other(d, J):
    if len(d) <= J:
        return d
    if set(d) == {2}:
        return [2] * (J + (len(d) - J) % 2 + 2 * random.randrange(4))
    while True:
        e = d[:J]
        for _ in range(random.randrange(1, 12)):
            e.append(2 if not e else random.choice([1, 2, 3, 2] if e[-1] == 2 else [2, 3]))
        if set(e) != {2}:
            return e


def main(J=2, seed=1, tapes=6000):
    random.seed(seed)
    n = halts = broken = 0
    for _ in range(tapes):
        L = "0" + tape([random.choice((2, 3)) for _ in range(random.randrange(1, 12))])
        R = "101"
        for _ in range(80):
            x = sweep(L, R)
            if x is None:
                halts += 1
                break
            L, R = x
            n += 1
            if not obeys(L, R):
                broken += 1
                break
            R2 = tape(other(distances(R), J))
            if obeys(L, R2):
                R = R2
    print(f"J={J}: {n} sweeps, {halts} halts, {broken} times the rule broke")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
