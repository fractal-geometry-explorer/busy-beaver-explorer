"""The context rewrite of the vampire family read as a stack of digits (a counter with borrows).

A context is 1 0^x1 1 0^x2 1 ... 1 0^xr 1 1? Write it as the digit stack (x1, ..., xr) of the zero gaps between its
1s, the last gap (always 0, the final 1 next to the head) dropped:  '1' = (),  '10001' = (3,),  '1011' = (1, 0).
Two shapes matter at the top of the stack (the end next to the head):

    A(P, x) = P + (x,)        the context ends in 1 0^x 1
    B(P, x) = P + (x, 0)      the context ends in 1 0^x 1 1

With b = q mod 2 from the E-pass (family.py), the generic rewrites are (offset a: next E-event at m + a):

    A(P, x), b = 0, x >= 2  ->  B(P, x - 2)      a = 5     (take 2 from the top digit, push a 0)
    A(P, x), b = 1, x >= 3  ->  A(P, x - 3)      a = 8     (take 3)
    B(P, x), b = 0, x >= 2  ->  A(P, x - 2)      a = 5     (take 2, pop the 0)
    B(P, x), b = 1, x >= 2  ->  A(P + (x - 2,), 3)  a = 2  (take 2, push a 3)

When the top digit is too small the rewrite borrows from the digits below (a = 11, 14, 17 for deeper borrows); the
two halting entries are borrows that run out of stack: (0, 0, 0, 0) = '11111' and (0, 0, 0, 1, 0) = '1111011',
both with b = 1.  The rewrite never reads F0, so this holds for all three variants.

usage: python3 counter.py check     the four generic rules against simulation (family.rule), 234 cases
       python3 counter.py borrows   every non-generic rewrite of contexts reachable from '1' (up to 13 cells)
       python3 counter.py bits N    statistics of b along the first N passes of orbit O2 (fair coin test)
"""
import collections
import sys

import family as F


def tok(c):
    g = [len(x) for x in c.split("1")[1:]]
    assert g[-1] == 0, c
    return tuple(g[:-1])


def untok(t):
    return "".join("1" + "0" * x for x in t) + "1"


def generic(t, b):
    """(next stack, a) by the four generic rules, or None when the rewrite borrows"""
    if len(t) >= 2 and t[-1] == 0 and t[-2] >= 2:          # B(P, x)
        P, x = t[:-2], t[-2]
        return (P + (x - 2,), 5) if b == 0 else (P + (x - 2, 3), 2)
    if t and t[-1] >= 2 and not (b == 1 and t[-1] < 3):    # A(P, x)
        P, x = t[:-1], t[-1]
        return (P + (x - 2, 0), 5) if b == 0 else (P + (x - 3,), 8)
    return None


def simulated(t, b):
    r = F.rule("1LC", untok(t), b)
    return r if r == "HALT" else (tok(r[0]), r[1])


def check():
    n = bad = 0
    for P in [(), (0,), (2,), (0, 3), (1, 0, 2), (5,), (0, 1, 0), (1, 1)]:
        for x in range(2, 12):
            for t in (P + (x,), P + (x, 0)):
                for b in (0, 1):
                    g = generic(t, b)
                    if g is None:
                        continue
                    n += 1
                    if simulated(t, b) != g:
                        bad += 1
                        print("MISMATCH", t, b, simulated(t, b), g)
    print(n, "generic rewrites checked against simulation,", bad, "mismatches")


def borrows(maxlen=13):
    seen, q = set(), collections.deque([()])
    rows = []
    while q:
        t = q.popleft()
        if t in seen or len(untok(t)) > maxlen:
            continue
        seen.add(t)
        for b in (0, 1):
            r = simulated(t, b)
            if r != "HALT":
                q.append(r[0])
            if generic(t, b) is None:
                rows.append((t, b, r))
            else:
                assert generic(t, b) == r, (t, b, r)
    for t, b, r in sorted(rows, key=lambda x: (len(x[0]), x[0], x[1])):
        print(untok(t), t, "b =", b, "->", r if r == "HALT" else (untok(r[0]), r[0], "a = %d" % r[1]))
    print(len(seen), "stacks reachable;", len(rows), "borrowing rewrites; all others generic")


def bits(N):
    e, u, f, v = F.VARIANTS["1LC"]
    c, n, bs, per = "1", 19, [], collections.defaultdict(lambda: [0, 0])
    for k in range(N):
        q = n // 2 - 1 + e if n % 2 == 0 else (n - 3) // 2 + f
        b = q % 2
        bs.append(b)
        per[c][b] += 1
        r = F.next_event("1LC", c, n)
        if r == "HALT":
            break
        c, n = r
    print("passes", len(bs), "mean b %.4f" % (sum(bs) / len(bs)),
          "P(b_k = b_k+1) %.4f" % (sum(bs[i] == bs[i + 1] for i in range(len(bs) - 1)) / (len(bs) - 1)))
    for c, (z, o) in sorted(per.items(), key=lambda kv: -sum(kv[1]))[:10]:
        print("  context %-10s visits %6d  P(b = 1) %.3f" % (c, z + o, o / (z + o)))


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    if cmd == "check":
        check()
    elif cmd == "borrows":
        borrows()
    elif cmd == "bits":
        bits(int(sys.argv[2]))
