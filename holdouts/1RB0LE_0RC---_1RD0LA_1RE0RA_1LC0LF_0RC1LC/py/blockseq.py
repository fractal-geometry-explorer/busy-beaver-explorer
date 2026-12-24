"""1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC as a list of block sizes, and the rules of the wall.

At an E0 moment (see wordmodel.py) the tape is blocks of 1s separated by single 0s.  The blocks alternate between
a lone 1 and a block of 4a+1 ones (a >= 0); write the tape as the list of the values a.  Exactly one block has
4S+2 ones: the marker <S>, two neighbouring blocks fused, the lone 1 between them missing.  The tape ends `0 1 1`.

    L <S> R        L: the values left of the marker (the wall),  R: the values right of it (the word u)

In the letters of wordmodel.py,  x^a y^j x^b  is  a, 0^(j-1), b ; the background (x y)^n is 1^n.

Rule D on values (`d_at`), at a run of zeros 0^z:
    z >= 3:  three zeros are removed;   z = 2:  a, 0, 0, b -> a+b;   z = 1:  p, i, 0, i' -> p+1, 0^(i-1), i'-1.
One double bounce applies it at the rightmost run of zeros of R and appends 1, 1 at the right end.

A turn is a double bounce from a moment where R has no zero.  What it does to the wall:
    flip:       L has no zero except perhaps its last value.  Every a >= 2 becomes 1, 0^(a-1); a last value 0
                becomes 1, otherwise a 0 is appended.  The marker becomes <1> if it was <0>, else <0>.  The head
                reaches the left end of the tape, which moves 2 cells.
    wall step:  L has a zero before its last value.  Rule D at the rightmost run of zeros before the last value;
                then the last value gains 2 and  2, 0  is appended; the marker becomes <1>.  Checked for <0> with
                any R, and for <1> and <2> when R starts with at least six 1s.
So the wall follows the same rule D as the word, one step per turn, with 2, 2 in place of 1, 1.

Not covered (and not understood yet): what the turn does to R; a marker above 0 with a short plain front; a run
of zeros of R that touches the marker; a rule-D pattern that touches the left end of the tape.

usage:  blockseq.py wall [N] [SEED]    compare `wall` with the machine on N random walls
        blockseq.py show L S R         one double bounce of the machine, e.g.  show 3,1,1,0,2 0 1,1,1,1,1,1,2,1,1,1,1,1
"""
import random
import sys

from wordmodel import T, E


def encode(L, S, R):
    return ("1" + "".join("0" + "1" * (4 * a + 1) + "01" for a in L) + "0" + "1" * (4 * S + 2)
            + "".join("010" + "1" * (4 * b + 1) for b in R) + "011")


def decode(cells):
    bl = [len(b) for b in cells.split("0")]
    if bl[-1] != 2 or bl[0] != 1:
        return None
    bl = bl[1:-1]
    mk = [i for i, b in enumerate(bl) if b % 4 == 2]
    if len(mk) != 1:
        return None
    i = mk[0]
    lb, rb = bl[:i], bl[i + 1:]
    if len(lb) % 2 or len(rb) % 2:
        return None
    if any(b != 1 for b in lb[1::2]) or any(b % 4 != 1 for b in lb[0::2]):
        return None
    if any(b != 1 for b in rb[0::2]) or any(b % 4 != 1 for b in rb[1::2]):
        return None
    return [b // 4 for b in lb[0::2]], bl[i] // 4, [b // 4 for b in rb[1::2]]


def machine_step(L, S, R, max_steps=5 * 10 ** 7):
    """The machine itself from the E0 moment (L, S, R), blank tape on both sides, to the next E0 moment that
    reads as a list of values."""
    c = encode(L, S, R)
    pad = 400
    tape = bytearray(pad) + bytearray(int(ch) for ch in c) + bytearray(40000)
    lo = pad
    p = hi = pad + len(c)
    s = E
    for _ in range(max_steps):
        t = T[(s, tape[p])]
        if t is None:
            return "HALT"
        tape[p] = t[0]
        p += t[1]
        s = t[2]
        if p < lo:
            lo = p
        elif p > hi:
            hi = p
            if s == E and (p - lo - 3) % 4 == 0 and tape[p - 3:p] == b"\0\1\1":
                d = decode("".join(map(str, tape[lo:p])))
                if d is not None:
                    return d
    return "TIMEOUT"


def flip(v):
    out = []
    for a in v:
        out += [a] if a < 2 else [1] + [0] * (a - 1)
    return out


def d_at(v, hi):
    """Rule D at the rightmost run of zeros that ends before index hi; None when the pattern does not fit."""
    e = hi
    while e > 0 and v[e - 1] != 0:
        e -= 1
    if e == 0:
        return None
    s = e
    while s > 0 and v[s - 1] == 0:
        s -= 1
    z = e - s
    if z >= 3:
        return v[:s] + [0] * (z - 3) + v[e:]
    if z == 2:
        if s == 0 or e >= len(v):
            return None
        return v[:s - 1] + [v[s - 1] + v[e]] + v[e + 1:]
    if s < 2 or e >= len(v):
        return None
    return v[:s - 2] + [v[s - 2] + 1] + [0] * (v[s - 1] - 1) + [v[e] - 1] + v[e + 1:]


def wall(L, S):
    """(L', S') after a turn, or None when not covered."""
    if 0 not in L[:-1]:
        if L and L[-1] == 0:
            return flip(L[:-1]) + [1], (1 if S == 0 else 0)
        return flip(L) + [0], (1 if S == 0 else 0)
    r = d_at(L, len(L) - 1)
    if r is None or r[-1] + 2 < 0 or min(r[:-1]) < 0:
        return None
    return r[:-1] + [r[-1] + 2, 2, 0], 1


def fmt(L, S, R):
    def rl(v):
        out = []
        for a in v:
            if out and out[-1][0] == a:
                out[-1][1] += 1
            else:
                out.append([a, 1])
        return " ".join(str(a) if n == 1 else f"{a}^{n}" for a, n in out)
    return f"{rl(L)} <{S}> {rl(R)}"


def check_wall(n=400, seed=1):
    rnd = random.Random(seed)
    ok = {"flip": 0, "wall step": 0}
    for _ in range(n):
        L = [rnd.choice([0, 0, 1, 1, 1, 2, 2, 3, 4]) for _ in range(rnd.randint(0, 9))]
        if rnd.random() < 0.8:
            L = [rnd.choice([1, 2, 3])] * 2 + L
        S = rnd.choice([0, 0, 1, 2])
        R = [1] * rnd.randint(6, 10) + [rnd.choice([2, 3])] + [1] * rnd.randint(5, 9)
        want = wall(L, S)
        if want is None:
            continue
        got = machine_step(L, S, R)
        assert not isinstance(got, str) and (got[0], got[1]) == want, (L, S, R, got, want)
        ok["wall step" if 0 in L[:-1] else "flip"] += 1
    print(f"the wall rules equal the machine on {ok['flip']} flips and {ok['wall step']} wall steps")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "wall":
        check_wall(*(int(v) for v in a[1:]))
    elif a and a[0] == "show":
        L, S, R = [[int(v) for v in s.split(",") if v] for s in a[1:4]]
        r = machine_step(L, S[0], R)
        print(fmt(L, S[0], R), " -> ", r if isinstance(r, str) else fmt(*r))
    else:
        print(__doc__)
