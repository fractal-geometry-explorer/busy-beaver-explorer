"""The stack map of 1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB, checked on the machine for a grid of values.

A sample is the head in E on a 0 at the left end with the tape  1^X 1110 0000 a^s1 b a^s2 b ... b a^sm T  on blank
tape (a = 10, b = 110, T = 1 or 11), or  1^X 1110 1  (empty stack).  `step(X, stack, tail)` runs the machine from
one sample to the next and reads it back.  The checks compare four rules with the machine:

  push     X = 4n, stack non-empty        ->  X/2, stack [n, s1 - 1, s2, ...]
  grow     X = 4n, empty                  ->  6n + 2, empty
  split    X = 4n + 2, empty              ->  2n + 4, stack [n]
  fold1    X = 4m + 2, one entry s, T = 1 ->  s odd: 2s + 6m + 6, empty;  s even: 2s + 2m + 12, stack [m - 2]

The fold with two or more entries (X = 2 mod 4) is not decoded: it is a nested zigzag in the middle of the tape.

usage: python3 stack_rules.py [MAXX]      (default 100; about a minute)
"""
import re
import sys

W = [[1, 0], [1, None], [1, 1], [1, 0], [1, 0], [0, 0]]
MV = [[1, 1], [1, 0], [-1, 1], [-1, -1], [1, -1], [1, 1]]
NX = [[1, 2], [2, None], [3, 4], [4, 3], [0, 5], [2, 1]]


def tape(X, stack, tail="1"):
    if stack is None:
        return "1" * X + "1110" + "1"
    s = "1" * X + "1110" + "0000"
    for i, v in enumerate(stack):
        s += "10" * v + ("110" if i < len(stack) - 1 else "")
    return s + tail


def read(s):
    m = re.match(r"(1*)1110(.*)$", s)
    if not m:
        return None
    X, rest = len(m.group(1)), m.group(2)
    if rest == "1":
        return X, None, ""
    if not rest.startswith("0000"):
        return X, "?", rest
    body, st, i, cnt = rest[4:], [], 0, 0
    while True:
        if body.startswith("110", i):
            st.append(cnt); cnt = 0; i += 3
        elif body.startswith("10", i):
            cnt += 1; i += 2
        else:
            break
    st.append(cnt)
    return X, st, body[i:]


def step(X, stack, tail="1", maxsteps=10 ** 8):
    s = tape(X, stack, tail)
    t = bytearray(len(s) * 8 + 2000)
    off = len(s) * 3 + 1000
    for i, c in enumerate(s):
        t[off + i] = int(c)
    pos, q, lo, n = off - 1, 4, off, 0
    while n < maxsteps:
        b = t[pos]
        w = W[q][b]
        if w is None:
            return "halt"
        t[pos] = w
        if w and pos < lo:
            lo = pos
        pos += MV[q][b]
        q = NX[q][b]
        n += 1
        if q == 4 and t[pos] == 0 and pos < lo:
            hi = max(i for i in range(len(t)) if t[i])
            return read("".join(map(str, t[pos + 1:hi + 1])))
    return "long"


def main():
    maxx = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    bad = checked = 0
    def check(got, want, what):
        nonlocal bad, checked
        checked += 1
        if got[:2] != want:
            bad += 1
            print("MISMATCH", what, got, want)
    for n in range(2, maxx // 4 + 1):
        check(step(4 * n, None), (6 * n + 2, None), ("grow", 4 * n))
        check(step(4 * n + 2, None), (2 * n + 4, [n]), ("split", 4 * n + 2))
        for s1 in range(1, 12):
            for s2 in (None, 3, 8):
                st = [s1] if s2 is None else [s1, s2]
                check(step(4 * n, st), (2 * n, [n, s1 - 1] + st[1:]), ("push", 4 * n, st))
    for m in range(2, maxx // 4 + 1):
        for s in range(1, 2 * m + 20):
            want = (2 * s + 6 * m + 6, None) if s % 2 else (2 * s + 2 * m + 12, [m - 2])
            check(step(4 * m + 2, [s]), want, ("fold1", 4 * m + 2, s))
    print(checked, "cases,", bad, "mismatches")


if __name__ == "__main__":
    main()
