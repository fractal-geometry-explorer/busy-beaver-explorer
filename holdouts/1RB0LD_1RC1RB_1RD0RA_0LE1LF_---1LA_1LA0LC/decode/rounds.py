#!/usr/bin/env python3
"""The round rule of 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC, against direct simulation (rounds.cpp).

  g++ -O2 -o rounds rounds.cpp
  python3 rounds.py rule SEED     500 random lists with entries of 2 and more, one round each
  python3 rounds.py real STEPS    every round of the run from blank tape whose list has no defect near the front
  python3 rounds.py halt          2,275 lists with small entries, one round each: does any halt?
"""
import collections, itertools, os, random, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TAIL = [50, 60, 70, 80, 90, 100, 110, 120]


class Uncovered(Exception):
    pass


def new_round(l):
    """One round from the tape 1; a, b, c, ... (all entries at least 2, l long enough)."""
    a, b, *l = l
    out, state = [b + 1], "P"
    while True:
        if len(l) < 4:
            raise Uncovered("ran into the end of the list")
        if 1 in l[:3]:
            raise Uncovered("an entry 1")
        if state == "P":                       # the change arrives at c, d, e, ...
            c, d, e = l[:3]
            if d >= 4:
                return out + [c + 6, d - 2] + l[2:]
            if d == 3:
                l = [c + 7 + e] + l[3:]
            else:
                out += [c + 5, 2]
                l, state = l[2:], "Q"
        else:                                  # it has passed a 2
            e, f, g = l[:3]
            if f >= 4:
                out += [e, f - 2]
                l, state = l[2:], "P"
            elif g == 2:
                raise Uncovered("small entry behind a 2")
            elif f == 3:
                out += [e + 5, 2]
                l = [g - 1] + l[3:]
            else:
                l, state = [e + g + 1] + l[3:], "P"


def simulate(lists):
    text = "".join(" ".join(map(str, l)) + "\n" for l in lists)
    r = subprocess.run([HERE + "/rounds", "lists"], input=text, capture_output=True, text=True, check=True)
    return [s.split() for s in r.stdout.splitlines()]


def rule(seed):
    random.seed(seed)
    lists = [[60, 12] + [random.choice((2, 2, 3, 4, 5, 6, 9, 14)) for _ in range(random.randint(2, 9))] + TAIL
             for _ in range(500)]
    count = collections.Counter()
    for l, got in zip(lists, simulate(lists)):
        try:
            want = new_round(l)
        except Uncovered as e:
            count[str(e)] += 1
            continue
        # the right end of the list has its own changes: compare up to two entries before it
        n = len(want) - 2
        ok = got[:n] == [str(x) for x in want[:n]]
        count["agrees" if ok else "DIFFERS"] += 1
        if not ok:
            print(l, "rule", want, "run", got)
    print(dict(count))


def real(steps):
    r = subprocess.run([HERE + "/rounds", "blank", str(steps)], capture_output=True, text=True, check=True)
    rows = []
    for s in r.stdout.splitlines():
        assert s != "HALT"
        rows.append([int(x) for x in itertools.takewhile(str.isdigit, s.split())])
    count = collections.Counter()
    for l, m in zip(rows, rows[1:]):
        if len(l) < 12 or len(m) < 12:
            count["defect among the first 12 entries, or short list"] += 1
            continue
        try:
            want = new_round(l)
        except Uncovered as e:
            count[str(e)] += 1
            continue
        n = min(len(want), len(m), 40) - 3
        if want[:n] == m[:n]:
            count["agrees"] += 1
        else:
            k = next(i for i in range(n) if want[i] != m[i])
            count["differs, with an entry 1 among those compared" if 1 in l[:n + 4] else "differs, no entry 1"] += 1
            if 1 not in l[:n + 4]:
                print("first difference at", k, "before", l[:k + 9], "after", m[:k + 6], "rule", want[:k + 6])
    print(len(rows), "round starts:", dict(count))


def halt():
    tail = [30, 40, 50, 60, 70, 80, 90, 100]
    lists = [[60, 12, *l] + tail for n in (2, 3, 4) for l in itertools.product((1, 2, 3, 4, 5), repeat=n)]
    random.seed(1)
    lists += [[60, 12] + [random.choice((1, 1, 2, 2, 3, 4, 7)) for _ in range(random.randint(5, 12))] + tail
              for _ in range(1500)]
    got = simulate(lists)
    print(len(lists), "lists;", sum(g == ["HALT"] for g in got), "halt;",
          sum(all(x.isdigit() for x in g) for g in got), "end the round as a list without defects")


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "rule":
        rule(int(sys.argv[2]))
    elif cmd == "real":
        real(int(float(sys.argv[2])))
    else:
        halt()
