#!/usr/bin/env python3
"""The regular right part of 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA as a wall with five modes and one counter.

At a visit to a fresh right cell the tape is  left part, then (11100)-periodic cells, then 110 with C on the last cell.
When the head has left the periodic part to the left, that part reads  P P ... P (cut) 0  for one of five words P: the
mode of the wall.  Its length D (number of cells right of the cut) is the counter.  Until the head comes back only the
left part changes; when it crosses the cut to the right in state q, what happens next depends on the mode, on q and on
the few cells left of the cut, not on D, as long as D is large enough.  So the machine is a head on the left part, a wall
with five modes, and the counter D.

  python3 wall.py uniform        the wall's answers are the same for 3 to 20 periods (all modes, states, 8-cell edges)
  python3 wall.py run VISITS     the wall model against a direct run from blank tape, from right visit 40 on
  python3 wall.py closure K      n-gram closure of the wall model with K cells each side of the head, D not looked at
"""
import collections
import functools
import itertools
import sys

M = "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA"
TR = {}
for _s, _w in enumerate(M.split("_")):
    for _b in (0, 1):
        _t = _w[3 * _b:3 * _b + 3]
        TR[_s, _b] = None if _t[0] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)

# mode -> (periodic word read from the cut, number of cells of the last, cut copy); a single 0 follows
MODES = {"A": ("11010", 1), "B": ("10110", 3), "C": ("01101", 2), "D": ("01011", 4), "E": ("10101", 0)}
NAME = {v: k for k, v in MODES.items()}
SHORT = 3  # least number of whole periods for which the answers are uniform (checked by `uniform`)


def wall_cells(mode, periods):
    word, extra = MODES[mode]
    return word * periods + word[:extra] + "0"


def split_wall(r):
    """r, the cells right of the cut -> (cells in front of the periodic part, mode, D)."""
    for i in range(len(r) - 5):
        body = r[i:-1]
        if r[-1] == "0" and all(body[j] == body[j + 5] for j in range(len(body) - 5)):
            key = (body[:5], len(body) % 5)
            if len(body) >= 5 and key in NAME:
                return r[:i], NAME[key], len(body) + 1
    raise ValueError("no wall in " + r)


def go(t, p, s, hi, cut, visits):
    """Run until the head is left of the cut.  At a fresh right cell (once) the cut is moved to the left end of the
    periodic part there.  Returns (cells left of the cut, front, mode, D, state), or None for a halt."""
    while True:
        a = TR[s, t.get(p, 0)]
        if a is None:
            return None
        t[p] = a[0]
        p += a[1]
        s = a[2]
        if p < cut:
            front, mode, d = split_wall("".join(str(t[i]) for i in range(cut, hi + 1)))
            return "".join(str(t[i]) for i in range(cut)), front, mode, d, s
        if p > hi:
            hi = p
            visits += 1
            if visits > 1:
                raise ValueError("two visits")
            t.setdefault(hi, 0)
            j = hi - 3
            while j >= 5 and t[j] == t[j - 5]:
                j -= 1
            cut = max(j - 4, 1)


@functools.lru_cache(None)
def enter(mode, q, left, periods=14):
    """The head crosses the cut to the right in state q; `left`: the cells known left of the cut, nearest last."""
    r = wall_cells(mode, periods)
    t = dict(enumerate(map(int, left + r)))
    e = go(t, len(left), q, len(left) + len(r) - 1, len(left), 0)
    return e and (e[0], e[1], e[2], e[3] - len(r), e[4])


def uniform():
    n = halts = 0
    for mode in MODES:
        for q in range(6):
            for left in itertools.product("01", repeat=8):
                left = "".join(left)
                answers = {enter(mode, q, left, k) for k in range(SHORT, 21)}
                if len(answers) != 1:
                    print("NOT UNIFORM", mode, q, left, answers)
                    return
                n += 1
                halts += answers == {None}
    print(n, "answers, each the same for", SHORT, "to 20 periods;", halts, "are halts:",
          sorted({(m, "ABCDEF"[q]) for m in MODES for q in range(6) if enter(m, q, "0" * 8) is None}))


def direct(visits):
    """Direct run: yields (tape dict, lo, hi) at each visit to a fresh right cell."""
    t, p, s, lo, hi, n = {}, 0, 0, 0, 0, 0
    while n < visits:
        a = TR[s, t.get(p, 0)]
        t[p] = a[0]
        p += a[1]
        s = a[2]
        lo = min(lo, p)
        if p > hi:
            hi = p
            n += 1
            yield n, t, p, s, lo, hi


def at_visit(t, p, s, lo, hi):
    u = {i - lo: t.get(i, 0) for i in range(lo, hi + 1)}
    j = hi - lo - 3
    while j >= 5 and u[j] == u[j - 5]:
        j -= 1
    return go(u, p - lo, s, hi - lo, j - 4, 1)


def run(visits, first=40):
    gen = direct(visits)
    model = None
    least = None
    checked = 0
    for n, t, p, s, lo, hi in gen:
        if n < first:
            continue
        want = at_visit(t, p, s, lo, hi)
        if model is None:
            left, front, mode, d, q = want
            model = True
        else:
            # the wall model alone, up to its next right visit; compare the whole configuration after it
            cells = collections.defaultdict(int, enumerate(map(int, left + front)))
            cut, low, pos = len(left) + len(front), 0, len(left) - 1
            while True:
                if pos == cut:
                    known = "".join(str(cells[i]) for i in range(cut - 12, cut))
                    kept, front, mode, dd, q = enter(mode, q, known)
                    d += dd
                    newcut = cut - 12 + len(kept)
                    for i in range(len(known), len(kept)):
                        cells[cut - 12 + i] = int(kept[i])
                    for i, c in enumerate(front):
                        cells[newcut + i] = int(c)
                    visited = len(front) + dd + newcut - cut > 0
                    pos = newcut - 1
                    cut = newcut + len(front)
                    if visited:
                        break
                    continue
                a = TR[q, cells[pos]]
                cells[pos] = a[0]
                pos += a[1]
                q = a[2]
                low = min(low, pos)
            left = "".join(str(cells[i]) for i in range(low, pos + 1))
            assert (left.lstrip("0"), front, mode, d, q) == (want[0].lstrip("0"),) + want[1:], n
            checked += 1
        least = d if least is None else min(least, d)
    print(checked, "visits: the wall model gives the same tape, mode, length and state as the direct run; least D", least)


def closure(k):
    """n-gram closure of the wall model from right visit 200 of the run, k cells on each side of the head."""
    for n, t, p, s, lo, hi in direct(200):
        pass
    left, front, mode, _, q = at_visit(t, p, s, lo, hi)
    pad = "_" * (k + 1)
    far_l, far_r = collections.defaultdict(set), collections.defaultdict(set)
    wait_l, wait_r = collections.defaultdict(set), collections.defaultdict(set)
    redo = set()

    def add_l(g):
        if g[0] not in far_l[g[1:]]:
            far_l[g[1:]].add(g[0])
            redo.update(wait_l[g[1:]])

    def add_r(g):
        if g[-1] not in far_r[g[:-1]]:
            far_r[g[:-1]].add(g[-1])
            redo.update(wait_r[g[:-1]])

    def add_right(cells):
        for i in range(len(cells) - 1):
            add_r((cells[i:] + pad)[:k + 1])

    def succ(c):
        st, l, x, r = c
        a = TR[st, int(x)]
        if a is None:
            halts.append(c)
        elif a[1] == 1:
            g = l + str(a[0])
            add_l(g)
            if r[0] in MODES:
                e = enter(r[0], a[2], g)
                if e is None:
                    halts.append(c)
                    return
                kept, front, mode2, _, q2 = e
                for i in range(len(g), len(kept)):
                    add_l(kept[i - k:i + 1])
                add_right(front + mode2)
                # the head stands on the last cell of `kept`: look up the cells further left that its window needs
                words = [kept if len(kept) > len(g) else g]
                beyond = len(words[0]) - len(kept)
                while len(words[0]) - beyond < k + 1:
                    longer = []
                    for w in words:
                        wait_l[w[:k]].add(c)
                        longer += [f + w for f in far_l[w[:k]]]
                    if not longer:
                        return
                    words = longer
                for w in words:
                    w = w[:len(w) - beyond]
                    yield q2, w[-1 - k:-1], w[-1], (front + mode2 + pad)[:k]
            else:
                wait_r[r].add(c)
                for f in list(far_r[r]):
                    yield a[2], g[1:], r[0], r[1:] + f
        else:
            add_r(str(a[0]) + r)
            wait_l[l].add(c)
            for f in list(far_l[l]):
                yield a[2], f + l[:-1], l[-1], (str(a[0]) + r)[:-1]

    halts = []
    add_l("0" * (k + 1))
    add_r(pad)
    cells = "0" * (k + 2) + left
    for i in range(k, len(cells) - 1):
        add_l(cells[i - k:i + 1])
    add_right(front + mode)
    start = (q, cells[-1 - k:-1], cells[-1], (front + mode + pad)[:k])
    seen, todo = {start}, [start]
    while todo and not halts:
        for c in succ(todo.pop()):
            if c not in seen:
                seen.add(c)
                todo.append(c)
        todo.extend(redo)
        redo.clear()
    print("K =", k, ":", "a halt is reached, " + str(halts[0]) if halts else "closed, no halt,", len(seen), "situations")
    return seen, far_l, far_r


if __name__ == "__main__":
    if sys.argv[1] == "uniform":
        uniform()
    elif sys.argv[1] == "run":
        run(int(sys.argv[2]))
    else:
        closure(int(sys.argv[2]))
