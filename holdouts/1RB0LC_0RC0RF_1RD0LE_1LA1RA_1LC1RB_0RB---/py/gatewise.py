"""Run many cycles of 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- at once, gate by gate (README, "Gate by gate").

This is the program of lean/NestRun.lean, which is proved there.  Here it also keeps the gates, so that they can be
compared with cyclerun.py, which takes one cycle after the other.

A list of operations goes through the tape from the left to the right.  An operation is MARK (a visit with the marker
in front) or a block (a, k, t, u): a visits, k words off, t visits, u words on.  A gate is (words, flag, joint), the joint
0 for nothing, 1 for the marker, 2 to 4 for the three waiting phases.

usage: python3 gatewise.py CYCLES         the number of gates and a lower bound for the steps
       python3 gatewise.py --check N      gates and counter after up to N cycles against cyclerun.py
       python3 gatewise.py ROUNDS D       the run from state D, which is the partner's (lean/RoundD.lean)
       python3 gatewise.py --check N D    gates and counter after each of N rounds against nestsim.py
       python3 gatewise.py --front N K    front and first K gates after N rounds from state D, for c/fronts.cpp
"""
import sys

MARK = None
GROW = [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1]        # words gained by a visit to the end, for each tail
NEXT = [1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 4]       # the next tail (7 to 10: short-lived forms)
NEED = [5, 4, 4, 3, 2, 1, 0]                    # words the marker needs at the counter, less one


class Stuck(Exception):
    """No rule fits."""


def join(x, y):
    """Two blocks in a row as one."""
    a, k, t, u = x
    b, k2, t2, u2 = y
    if k == 0 and u == 0:
        return a + t + b, k2, t2, u2
    if k2 <= u:
        return a, k, t + b + t2, u - k2 + u2
    return a, k + k2 - u, t + b + t2, u2


def emit(out, block):
    if out and out[-1] is not MARK:
        out[-1] = join(out[-1], block)
    else:
        out.append(block)


def gate(g, ops):
    """A gate works off its list: the gate afterwards, and the list for the part behind it."""
    (n, f, j), out = g, []
    for op in ops:
        if op is MARK:
            if j != 0 or n < 1:
                raise Stuck(f"marker in front of a gate {n, f, j}")
            emit(out, (0, 1, (n + 1) // 2 if f else n // 2 + 1, 0))
            n, f, j = (n + 2, 0, 2) if (n + f) % 2 else (n + 1, 1, 1)
            continue
        a, k, t, u = op
        if n < k + 1:
            raise Stuck(f"{k} words off a gate of {n}")
        n, t = n - k, t + a
        while t and j:
            t -= 1
            if f:
                f = 0
            elif j == 1:
                out.append(MARK)
                j, f = 0, 1
            elif j == 2:
                emit(out, (0, 1, 0, 0))
                j = 3
            elif j == 3:
                j = 4
            else:
                emit(out, (1, 0, 0, 0))
                j, f = 1, 1
        if t:
            emit(out, (t // 2 if f else (t + 1) // 2, 0, 0, 0))
            f ^= t & 1
        n += u
    return (n, f, j), out


def visits(n, i, t):
    """t visits to the end of the tape: n words and tail i."""
    while t and i >= 7:
        n, i, t = n + GROW[i], NEXT[i], t - 1
    n += 2 * (t // 7)
    for _ in range(t % 7):
        n, i = n + GROW[i], NEXT[i]
    return n, i


def end(n, i, ops):
    """The end of the tape works off its list: (n, i, None, [], bound), or, when the marker leaves a gate of g words with
    a new end behind it, (1, 0, g, the rest of the list, bound)."""
    bound = 0
    for pos, op in enumerate(ops):
        if op is MARK:
            if i >= 7 or n < NEED[i] + 1:
                raise Stuck(f"marker at the end {n, i}")
            laps, left = divmod(n - NEED[i], 5)
            bound += 200 * laps * laps
            n = 7 - i + 7 * laps + [2, 4, 4, 6, 6][left]
            if left == 2:
                return 1, 0, n, ops[pos + 1:], bound
            i = [4, 1, None, 3, 7][left]
        else:
            a, k, t, u = op
            n, i = visits(n, i, a)
            if n < k + 1:
                raise Stuck(f"{k} words off an end of {n}")
            n, i = visits(n - k, i, t)
            n += u
    return n, i, None, [], bound


def cycle_ops(cycles):
    """What the part behind the first gate gets in that many cycles."""
    ops = []
    for _ in range(cycles):
        emit(ops, (0, 1, 318, 0))
        ops.append(MARK)
        emit(ops, (45, 0, 0, 0))
    return ops


def round_ops(rounds):
    """The run from state D: what all the gates get in that many rounds, the first one with a front of 72 words."""
    ops = []
    for i in range(32, 32 + rounds):
        for op in ((1, 0, 0, 0), MARK, (0, 1, i + 3, 1), (0, 2, 1, 0), MARK, (0, 1, i + 2, 1),
                   (0, 2, 1, 0), MARK, (0, 1, i + 2, 1), (0, 1, 0, 0)):
            if op is MARK:
                ops.append(MARK)
            else:
                emit(ops, op)
    return ops


def run(count, start="A"):
    """The gates (from state A without the first one) and the end (words, tail) after that many cycles or rounds, and
    the bound."""
    if start == "D":
        ops, n, i = round_ops(count), 43, 2          # the start form after 233,971 steps
    else:
        ops, n, i = cycle_ops(count), 14, 4          # the start form after 9,106,450 steps
    gates, total = [], 0
    while True:
        n, i, g, ops, bound = end(n, i, ops)
        total += bound
        if g is None:
            return gates, (n, i), total
        g, ops = gate((g, 1, 0), ops)
        gates.append(g)


def listed(x):
    """A nest of nestsim.py as gates and end."""
    from nestsim import Frontier, Gate, Phase
    gates = []
    while isinstance(x, Gate):
        z = x.inner
        j = 1 if isinstance(z, Frontier) else 2 + z.k if isinstance(z, Phase) else 0
        gates.append((x.n, x.flag, j))
        x = z.x if j else z
    return gates, x


def check_d(rounds):
    from nestsim import Counter, NestSim
    s, r, same = NestSim(state="D"), 0, 0
    while r <= rounds:
        if s.steps < 233971 or not (s.state == "B" and len(s.L) == 4 and s.peek(s.R, 6) == "001110"):
            s.move()
            continue
        gates, x = listed(s.parse_nest([e[:] for e in s.R]).x)
        if isinstance(x, Counter) and x.i < 7:       # short-lived forms at the end are written in another way
            assert (gates, (x.n, x.i)) == run(r, "D")[:2], r
            same += 1
        r += 1
        s.move()
    print(f"start and {rounds} rounds: {same} tapes compared, all the same; {len(gates)} gates at the end")


def check(cycles):
    import cyclerun
    from nestsim import Counter, NestSim
    s = NestSim()
    while s.steps != 9106450:
        s.move()
    y = s.parse_nest([e[:] for e in s.R]).x.inner
    cyclerun.KEEP[0] = False
    for c in range(1, cycles + 1):
        y = cyclerun.one_cycle(y)[1]
        if c % 50 and c != cycles:
            continue
        gates, x = listed(y)
        assert isinstance(x, Counter), x             # a short-lived form at the end: choose another N
        assert (gates, (x.n, x.i)) == run(c)[:2], c
        print(f"{c} cycles: {len(gates)} gates and the counter are the same")


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        (check_d if sys.argv[3:] == ["D"] else check)(int(sys.argv[2]))
    elif sys.argv[1] == "--front":
        GATES, _, _ = run(int(sys.argv[2]), "D")
        print(72 + 2 * int(sys.argv[2]), *(x for g in GATES[:int(sys.argv[3])] for x in g))
    else:
        GATES, _, BOUND = run(int(sys.argv[1]), *sys.argv[2:])
        print(f"{len(GATES)} gates, at least 10^{(BOUND.bit_length() - 1) * 30102 // 100000} steps")
