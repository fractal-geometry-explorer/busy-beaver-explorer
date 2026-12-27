#!/usr/bin/env python3
"""The steps from the 16 fronts that put a number away, compared with the machine itself, cell by cell.

  lean StackTable.lean > TABLE       the 5616 cases that lean/StackRuns.lean proves (LEAN_PATH as in tools/lean/check.sh)
  stack_steps.py check TABLE [N]     N random cases from J and M to the next arrival, and every one of the 16 fronts from random k, m
                                     (default N = 600; all 5616 take 15 seconds)
  stack_steps.py summary TABLE       how the counts grow, and how many fronts there are

A case is `P (0.3)^J Q (0.3)^r 2.M END e` with J = 12 + rho + p j and M = 1200 + v + 12 n + d j; `lean/StackCases.lean` has the details.
"""
import random
import subprocess
import sys
import tempfile
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

from arrivals import END
from front_steps import PUT_AWAY, STACKS, fronts
from narrow_shape import pairs
from v_rule import V, word

HERE = Path(__file__).parent.parent
WAYS = [(2, 1, 10, 6, 60)] * 3 + [(10, 6, 50, 72, 900)]  # words used per round, gain of J and M, periods p and d


def table(path):
    count = lambda s: tuple(map(int, s.split(",")))
    out = {}
    for line in open(path):
        key, f, front, k, m = line.split("|")
        blocks = []
        for x in front.split():
            z, x = x.split(".")
            c, n = x.split("^")
            blocks.append((int(z), count(c), count(n)))
        out[tuple(map(int, key.split()))] = int(f), blocks, count(k), count(m)
    assert len(out) == 5616
    return out


def end(e):
    return word(pairs(END[e % 3]))


def text(cells):
    return "".join(map(str, cells))


def job(T, i, J, r, M, e, start=None):
    """the start (or the given one that leads to it) and the arrival that the table says"""
    p, d = WAYS[i][3:]
    j, rho = divmod(J - 12, p)
    n, v = divmod(M - 1200 - d * j, 12)
    assert J >= 12 and n >= 0
    at = lambda c: c[0] + c[1] * n + c[2] * j
    f, blocks, k, m = T[i, r, e, rho, v]
    ps, qs = STACKS[i]
    start = start or [1] * 11 + word(ps) + V * J + word(qs) + V * r + [0] * 3 + [1] * (M + 3) + end(e)
    goal = [1] * (f + 4)
    for z, c, x in blocks:
        goal += word([(z, at(c))]) * at(x)
    return text(start) + " " + text(goal + V * at(k) + [0] * 3 + [1] * (at(m) + 3) + end(e + 1))


def put_away(T, moves, front, e, k, m):
    """the whole step from one of the 16 fronts"""
    d, a, c, i, s = moves[front]
    use, dj, dm = WAYS[i][:3]
    q, r = divmod(k - d + a, use)
    f, ps = front[0], list(front[1])
    return job(T, i, s + dj * q, r, m + c + dm * q, e, [1] * (f + 4) + word(ps) + V * k + [0] * 3 + [1] * (m + 3) + end(e))


def to_stack():
    """the list `toStack` of lean/FrontSteps.lean: front -> (d, a, c, way, first J)"""
    body = (HERE / "lean" / "FrontSteps.lean").read_text().split("def toStack")[1].split(":= [")[1].split("\n\n")[0]
    out = {}
    for line in body.strip().splitlines():
        (f, ps, d, _, _, _, a, c), i, s = eval(line[: line.rindex("⟩") + 1].strip().replace("⟨", "(").replace("⟩", ")"))
        out[f, tuple(ps)] = d, a, c, i, s
    return out


def run(a):
    exe, lines = a
    return subprocess.run([exe, "3000000000"], input="\n".join(lines), capture_output=True, text=True, check=True).stdout.split()


def check(T, N):
    rnd, jobs = random.Random(1), []
    for i, r, e, rho, v in rnd.sample(sorted(T), N):
        p, d = WAYS[i][3:]
        j, n = rnd.randrange(3 if i < 3 else 2), rnd.randrange(12)
        jobs.append(job(T, i, 12 + rho + p * j, r, 1200 + v + 12 * n + d * j, e))
    moves = to_stack()
    assert set(moves) == {(f, tuple(ps)) for f, ps in fronts(PUT_AWAY)} and len(moves) == 16
    for front in moves:
        for e in range(3):
            k = rnd.randrange(200, 260)
            jobs.append(put_away(T, moves, front, e, k, 3 * k + 1200 + rnd.randrange(60)))
    with tempfile.TemporaryDirectory() as t:
        exe = t + "/reaches"
        subprocess.run(["cc", "-O2", "-o", exe, HERE / "c" / "reaches.c"], check=True)
        with Pool(4) as pool:
            got = [int(x) for part in pool.map(run, [(exe, jobs[a:a + 8]) for a in range(0, len(jobs), 8)], chunksize=1) for x in part]
    print(sum(x > 0 for x in got[:N]), "of", N, "cases and", sum(x > 0 for x in got[N:]), "of 48 whole steps reach the arrival of the table; the longest took", max(got), "steps")
    assert min(got) > 0 and len(got) == N + 48


def summary(T):
    forms, held = set(), Counter()
    for (i, *_), (f, blocks, k, m) in T.items():
        grow = [(z, c, n) for z, c, n in blocks if any(c[1:] + n[1:])]
        assert k[1] == 1 and m[1] == 5 and not any(c[1] + n[1] for _, c, n in blocks)
        forms.add((f, tuple((z, c[0] if not c[2] else "*", n[0] if not n[2] else "*") for z, c, n in blocks)))
        held[len(grow)] += 1
    print(len(forms), "fronts; how many numbers that grow with J they hold:", dict(sorted(held.items())))


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "check":
        check(table(sys.argv[2]), int((sys.argv + [600])[3]))
    elif len(sys.argv) > 2 and sys.argv[1] == "summary":
        summary(table(sys.argv[2]))
    else:
        print(__doc__)
