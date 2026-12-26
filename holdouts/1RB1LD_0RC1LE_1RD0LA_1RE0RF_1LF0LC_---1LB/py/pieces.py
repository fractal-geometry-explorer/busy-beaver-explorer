#!/usr/bin/env python3
"""The short pieces that stand between the numbers, for 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB.

At each start at the left end the tape is a word of pairs z.c (see list_map.py) behind the first block:
    first block, front, NUMBER, piece, NUMBER, piece, ..., NUMBER, end
A number is one of: 0.c^* and 2.c^* (a row of any length, also 0, of the same pair), 0.*r and 2.*r (a pair whose c leaves r mod 5).
pieces.txt lists the fronts with the number behind them and the pieces with the numbers on both sides ("$" is the end of the tape).
The words of the list are all chains of these; Words.has decides whether a tape is one.

  pieces.py close SEC SEED     first list, from the narrow shape: only numbers above 1000 count as numbers; words built from the list are run
  pieces.py grow SEC SEED      words of pieces.txt with numbers of all sizes are run; a start that is no word of the list adds to pieces.txt
  pieces.py real SEC           the machine's own run: how many starts at the left end are words of pieces.txt?
"""
import random
import sys
import time
from multiprocessing import Pool
from pathlib import Path

from list_map import Halt, Run, St
from narrow_shape import ENDS, pairs

H = 1000  # above this a number is large; up to 30 (a c) or 6 (a row) it is part of a piece; between, the word is skipped
SIZES = ((0, 4), (0, 20), (3, 40), (10, 100), None)  # None: large numbers


def split(runs, c_big=H, n_big=H):
    out, cur = [], []
    for (z, c), n in runs:
        if c > c_big and n == 1:
            big = f"{z}.*{c % 5}"
        elif n > n_big and c <= c_big:
            big = f"{z}.{c}^*"
        elif c > 30 or n > 6:
            return None
        else:
            cur += [(z, c)] * n
            continue
        out += [tuple(cur), big]
        cur = []
    return out + [tuple(cur)]


def items(first, w):
    """the front with the number behind it, and the pieces with both neighbours ("$" is the end of the tape)"""
    yield "front", first, w[0], w[1] if len(w) > 1 else "$"
    for i in range(1, len(w), 2):
        yield "piece", w[i], w[i + 1], w[i + 2] if i + 2 < len(w) else "$"


def build(w, rnd, size):
    first, parts = w
    s = St("F", 1, (), (0, first), ())
    for p in parts[::-1]:
        if isinstance(p, tuple):
            for x in p[::-1]:
                St.push(s.R, x)
            continue
        if size:
            v = rnd.randrange(*size)
        else:
            q = 10 ** rnd.randrange(5, 12)
            v = rnd.randrange(q, 10 * q)
        z, c = p.split(".")
        x, n = ((int(z), 5 * v + int(c[1:])), 1) if c[0] == "*" else ((int(z), int(c[:-2])), v)
        if n and s.R and s.R[-1][0] == x:
            s.R[-1][1] += n
        elif n:
            s.R.append([x, n])
    return s


def follow(job):
    w, seed, cap, size = job
    r, got = Run(build(w, random.Random(seed), size)), set()
    try:
        while r.n < cap:
            r.one()
            s = r.s
            if not size and not s.L and (s.m, s.b) == ("F", 1) and s.cur:
                q = split(s.R[::-1])
                if q:
                    got.update(items(s.cur[1], q))
    except Halt:
        return True, got
    return False, got


def words(known, n, rnd, size=None):
    fronts = sorted(i for i in known if i[0] == "front" and i[3] != "$")
    after = {}
    for i in sorted(i for i in known if i[0] == "piece"):
        after.setdefault(i[1], []).append(i)
    jobs = []
    while len(jobs) < n:
        _, first, front, k = rnd.choice(fronts)
        parts = [front]
        while k != "$" and len(parts) < 26:
            last = [i for i in after[k] if i[3] == "$"]
            _, _, piece, k2 = rnd.choice(last if len(parts) > 6 and last else after[k])
            parts += [k, piece]
            k = k2
        if k == "$":
            jobs.append(((first, parts), rnd.getrandbits(40), 1500, size))
    return jobs


def write(known):
    Path(__file__).with_name("pieces.txt").write_text("\n".join(sorted(map(line, known))) + "\n")


def close(pool, sec, rnd):
    t, known, runs, halts, new = time.time(), set(), 0, 0, 0
    jobs = [((7, [((0, 2),), "0.3^*", (), f"2.*{q}", tuple(pairs(e))]), rnd.getrandbits(40), 30000, None)
            for e in ENDS for q in (0, 2) for _ in range(60)]
    while time.time() - t < sec:
        for (w, *_), (halt, got) in zip(jobs, pool.imap(follow, jobs, chunksize=8)):
            runs += 1
            if halt:
                halts += 1
                print("HALT", w)
            if not got <= known:
                known |= got
                new = runs
        jobs = words(known, 1500, rnd)
    n = {k: sum(i[0] == k and i[3 if k == "front" else 1] != "$" for i in known) for k in ("front", "piece")}
    print(f"{n['front']} fronts with the number behind them, {n['piece']} pieces with their neighbours; {runs} words run, "
          f"the last new item came from word {new}; {halts} halts", flush=True)
    return known


class Words:
    def __init__(self, known):
        self.fronts, self.after, self.memo = {}, {}, {}
        for i in known:
            if i[0] == "front":
                self.fronts.setdefault(i[1], []).append((i, 0))
            else:
                self.after.setdefault(i[1], []).append((i, 0))

    def close(self, at):
        """at: places (item, position), ("number", k) and ("end",)"""
        todo, seen = list(at), set(at)
        while todo:
            x = todo.pop()
            if x[0] == "number":
                new = self.after.get(x[1], []) if x[1][-1] == "*" else []
            elif x[0] != "end" and x[1] == len(x[0][2]):
                new = [("end",) if x[0][3] == "$" else ("number", x[0][3])]
            else:
                new = []
            for y in new:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    def step(self, at, pair):
        if (at, pair) not in self.memo:
            z, c = pair
            new = set()
            for x in at:
                if x == ("number", f"{z}.{c}^*"):
                    new.add(x)
                elif x == ("number", f"{z}.*{c % 5}"):
                    new.update(self.after.get(x[1], []))
                elif x[0] not in ("number", "end") and x[0][2][x[1]:x[1] + 1] == (pair,):
                    new.add((x[0], x[1] + 1))
            self.memo[at, pair] = self.close(new)
        return self.memo[at, pair]

    def has(self, first, runs):
        at = self.close(self.fronts.get(first, []))
        for (z, c), n in runs:
            pair = z, c if c < 1000 else 1000 + c % 5  # no piece holds a longer block, and only c mod 5 counts
            for _ in range(n):
                now = self.step(at, pair)
                if now == at:
                    break
                at = now
        return ("end",) in at


def leaves(a):
    """run words until a start is no word of the list; return those starts, the number of starts and of halts"""
    known, jobs = a
    words, bad, n, halts = Words(known), [], 0, 0
    for w, seed, cap, size in jobs:
        r = Run(build(w, random.Random(seed), size))
        try:
            while r.n < cap:
                r.one()
                s = r.s
                if not s.L and (s.m, s.b) == ("F", 1) and s.cur:
                    n += 1
                    if not words.has(s.cur[1], s.R[::-1]):
                        bad.append((s.cur[1], [((z, c), k) for (z, c), k in s.R[::-1]]))
                        break
        except Halt:
            halts += 1
            print("HALT", w, seed, size)
    return bad, n, halts


def line(i):
    piece = "[" + " ".join(f"{z}.{c}" for z, c in i[2]) + "]"
    return f"{i[0]} {i[1]} {piece} {i[3]}"


def read():
    known = set()
    for text in open(Path(__file__).with_name("pieces.txt")):
        head, rest = text.split(" [")
        piece, after = rest.split("] ")
        kind, before = head.split()
        known.add((kind, int(before) if kind == "front" else before, tuple(pairs(piece)), after.strip()))
    return known


def grow(pool, sec, rnd):
    t, known = time.time(), read()
    while time.time() - t < sec:
        jobs = [j for size in SIZES for j in words(known, 400, rnd, size)]
        rnd.shuffle(jobs)
        res = pool.map(leaves, [(known, jobs[i::8]) for i in range(8)])
        bad = [b for x in res for b in x[0]]
        new = set()
        for first, runs in bad:
            new.update(items(first, split(runs, 30, 6)))
        new -= known
        print(f"{len(jobs)} words, {sum(x[1] for x in res)} starts, {sum(x[2] for x in res)} halts, {len(bad)} words left the list, "
              f"{len(new)} new items; {len(known) + len(new)} in all", flush=True)
        known |= new
    write(known)


def real(sec):
    t, r, words, n, bad = time.time(), Run(), Words(read()), 0, []
    while time.time() - t < sec:
        r.one()
        s = r.s
        if not s.L and (s.m, s.b) == ("F", 1) and s.cur:
            n += 1
            if not words.has(s.cur[1], s.R[::-1]):
                bad.append(n)
    print(f"{n} starts at the left end, {len(bad)} are no words of the list: numbers {bad[:30]}")


def main(what, *a):
    if what == "real":
        return real(float(a[0]))
    with Pool() as pool:
        if what == "close":
            print("\n".join(sorted(map(line, close(pool, float(a[0]), random.Random(int(a[1])))))))
        else:
            grow(pool, float(a[0]), random.Random(int(a[1])))


if __name__ == "__main__":
    if len(sys.argv) == {"close": 4, "grow": 4, "real": 3}.get("".join(sys.argv[1:2]), 0):
        main(*sys.argv[1:])
    else:
        print(__doc__)
