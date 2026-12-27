"""The map on lists of 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE, with exact step counts.

The whole tape is a list of numbers: runs of 1s, each followed by a single 0 (an empty run is a 0 beside a 0).  w lists
the runs left of the head (last = nearest), b those right of it (first = nearest); beyond both ends every run is empty.
Between moves the machine is in state E on the 0 between w and b.  lean/ListMap.lean proves the same map (`next`), with
a sweep cut into single passes.

  python3 list_map.py random 3000    random lists against the plain machine: same tape at exactly the same step, same halts
  python3 list_map.py run 1e8        the run from blank tape: every round start of the plain machine, at the exact step
  python3 list_map.py show 3,3 6     the first 6 rounds from a round start, move by move
  python3 list_map.py ends           the tape that halts and the tape whose round never ends
"""
import random
import sys

TM = {"A0": "1RB", "A1": "0LA", "B0": "0RC", "B1": "---", "C0": "0RD", "C1": "0RF",
      "D0": "1LD", "D1": "0LE", "E0": "0LA", "E1": "1LE", "F0": "1RA", "F1": "0RE"}


class Halt(Exception):
    """The machine halts; args[0] is the number of steps from the start of the move to the halting configuration."""


def move(w, b):
    """One move, from state E to state E: (w, b, steps)."""
    w, b = list(w), list(b)

    def at(i):
        return b[i] if i < len(b) else 0

    def pop():
        return w.pop() if w else 0
    t = pop()
    k = pop()
    if t == 1:  # a glider: the first block takes k, the second grows by 3
        return w, [k + at(0), at(1) + 3] + b[2:], k + 6 * at(0) + 9
    if t == 2:  # a split: k becomes a new first block
        return w, [k, at(0) + 3] + b[1:], k + 10
    if t >= 3:
        return w, [k, 3] + [0] * (t - 3) + b, k + t + 8
    w.append(k + 1)  # t = 0: a sweep
    n = 3
    while True:
        r = b.pop(0) if b else 0
        if r == 0:
            x = w.pop()
            return w, [x - 1 + at(0), at(1) + 3] + b[2:], n + 4 + 6 * at(0) + x
        if r % 2 == 0:  # an even block: 1, 1, ..., 1, 0, 1 go on the left and the sweep goes on
            w += [1] * (r // 2 - 1) + [0, 1]
            n += 3 * r - 1
            continue
        w += [1] * (r // 2)
        n += 6 * (r // 2)
        if at(0):  # an odd block ends the sweep
            return w, [at(0) - 1, at(1) + 3] + b[2:], n + 5 + 6 * at(0)
        if at(1):
            raise Halt(n + 3)
        w += [0, 2]
        b = b[2:]
        n += 4


def strip(w, b):
    i, j = 0, len(b)
    while i < len(w) and w[i] == 0:
        i += 1
    while j and b[j - 1] == 0:
        j -= 1
    return list(w[i:]), list(b[:j])


def plain(w, b):
    """The plain machine from (w, b): after every step (n, state, cells left of the head, cells from the head on)."""
    left = [c for x in w for c in [1] * x + [0]] or [0]
    right = [c for x in b for c in [1] * x + [0]]
    cells = [0] * 50 + left + right + [0] * 50
    p, q, n = 49 + len(left), "E", 0
    while True:
        a = TM[q + str(cells[p])]
        if a == "---":
            yield n, "halt", None
            return
        cells[p] = int(a[0])
        p += 1 if a[1] == "R" else -1
        q = a[2]
        n += 1
        if p < 2 or p > len(cells) - 3:
            cells = [0] * 200 + cells + [0] * 200
            p += 200
        yield n, q, (cells, p)


def same(w, b, cells, p):
    left = "".join("1" * x + "0" for x in w)[:-1]
    right = "0".join("1" * x for x in b)
    return (cells[p] == 0 and "".join(map(str, cells[:p])).lstrip("0") == left.lstrip("0")
            and "".join(map(str, cells[p + 1:])).rstrip("0") == right.rstrip("0"))


def check_random(count):
    rnd = random.Random(2)
    moves = halts = 0
    for _ in range(count):
        w = [rnd.choice([0, 1, 1, 1, 2, rnd.randrange(6)]) for _ in range(rnd.randrange(8))]
        b = [rnd.choice([0, 1, 2, 3, rnd.randrange(12)]) for _ in range(rnd.randrange(1, 6))]
        run, base = plain(w, b), 0
        for _ in range(20):
            try:
                w, b, d = move(w, b)
                halted = False
            except Halt as h:
                d, halted = h.args[0], True
            for n, q, at in run:
                if n - base == d:
                    break
                assert q != "halt"
            if halted:
                assert next(run)[1] == "halt"
                halts += 1
                break
            assert q == "E" and same(w, b, *at), (w, b)
            base = n
            moves += 1
    print(f"{moves} moves and {halts} halts agree with the plain machine, tape and step count")


def check_run(tmax):
    """Round starts (E on blank left tape, at a 0 with a 1 after it) of the plain machine against the map."""
    cells, p, q, n = [0] * 200000, 100000, "A", 0
    lo = p
    want, w, b, found = 33, [], [3, 3], 0
    trans = {(k[0], int(k[1])): (int(v[0]), 1 if v[1] == "R" else -1, v[2]) for k, v in TM.items() if v != "---"}
    while n < tmax:
        x, d, q = trans[q, cells[p]]
        cells[p] = x
        p += d
        n += 1
        lo = min(lo, p)
        if n == want:
            assert q == "E" and not any(cells[lo:p + 1])
            got = "".join(map(str, cells[p + 1:p + 1 + sum(b) + len(b)])).rstrip("0").split("0")
            assert [len(g) for g in got] == b, (n, got, b)
            found += 1
            last = (n, b)
            while True:
                w, b, s = move(w, b)
                want += s
                w, b = strip(w, b)
                if not w:
                    break
    print(f"{found} round starts of the plain run agree, tape and step; the last is step {last[0]:,}: {last[1]}")


def show(b, rounds):
    w, n = [], 0
    while rounds >= 0:
        w, b = strip(w, b)
        if not w:
            rounds -= 1
        print(f"{n:>8}  {' '.join(map(str, w))} E> {' '.join(map(str, b))}")
        w, b, s = move(w, b)
        n += s


def ends():
    w, b, n = [], [10, 8, 39], 0
    try:
        while True:
            w, b, s = move(w, b)
            n += s
    except Halt as h:
        n += h.args[0]
        print(f"round start 10 8 39: halts after {n + 1} steps, from E at {' '.join(map(str, w))} | {' '.join(map(str, b))}")
        assert next(m for m, q, _ in plain([], [10, 8, 39]) if q == "halt") == n
    w, b, n, seen = [], [8, 3], 0, []
    while len(seen) < 4:
        if w[-3:] == [1, 1, 0] and b == [6, 24, 6]:
            seen.append((n, len(w)))
        w, b, s = move(w, b)
        n += s
    print("round start 8 3: left ends in 1 1 0 with 6 24 6 on the right at (step, runs on the left):", seen)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "ends"
    if cmd == "random":
        check_random(int(sys.argv[2]))
    elif cmd == "run":
        check_run(int(float(sys.argv[2])))
    elif cmd == "show":
        show([int(x) for x in sys.argv[2].split(",")], int(sys.argv[3]))
    else:
        ends()
