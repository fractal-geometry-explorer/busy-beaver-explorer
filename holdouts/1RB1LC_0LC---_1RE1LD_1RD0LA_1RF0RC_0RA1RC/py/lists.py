"""The list of counters of 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC, on the raw machine.

At a visit to the left end the tape is  C> 1 (10)^a0 s1 (10)^a1 s2 (10)^a2 ...  : a wall a0 and counters ai behind
separators si (one cell, 0 or 1).  A list is (a0, [[s1, a1], [s2, a2], ...]).

  python3 lists.py check 2e6      compare the drain step (lean/Drain.lean: `drain`) with every visit of the run
  python3 lists.py halting 3 3    lists of at most 3 counters of size at most 3 that halt (raw machine)
"""
import itertools
import sys

M = "1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC"
TR = {}
for q in range(6):
    for b in range(2):
        p = M[q * 7 + b * 3:q * 7 + b * 3 + 3]
        TR[q, b] = None if p[0] == '-' else (int(p[0]), 1 if p[1] == 'R' else -1, ord(p[2]) - 65)


def render(a0, L):
    s = "1" + "10" * a0
    for (x, a) in L:
        s += str(x) + "10" * a
    return s


def parse(t):
    """Greedy reading of a tape string that starts with the wall's 1."""
    t = t + "0000"
    i = 1
    a = 0
    while t.startswith("10", i):
        a += 1
        i += 2
    a0, L = a, []
    while i < len(t):
        s = int(t[i])
        i += 1
        a = 0
        while t.startswith("10", i):
            a += 1
            i += 2
        L.append([s, a])
    while L and L[-1] == [0, 0]:
        L.pop()
    return a0, L


def drain(a0, L):
    """The drain step of `drain` in lean/Drain.lean; None where it does not apply."""
    L = [list(x) for x in L]
    if a0 < 2:
        return None
    for j, (s, a) in enumerate(L):
        if a == 0:
            return None
        if s == 1:
            for i in range(j):
                L[i][0] = 1
            L[j] = [0, a - 1]
            return a0 + 2, L
    return None


def run(a0, L, max_steps, max_visits=None):
    """Raw machine from the list.  Yields ('visit', steps, a0, L) at each later visit of that shape, then
    ('halt', steps) or ('end', steps)."""
    t = [int(c) for c in render(a0, L)] + [0] * 8
    pos, q = 0, 2
    seen = 0
    for n in range(1, max_steps + 1):
        x = TR[q, t[pos]]
        if x is None:
            yield ('halt', n - 1)
            return
        t[pos] = x[0]
        pos += x[1]
        q = x[2]
        if pos < 0:
            t.insert(0, 0)
            pos = 0
        if pos >= len(t) - 2:
            t += [0] * 8
        if q == 2 and pos == 0 and t[0] == 1 and t[1] == 1 and t[2] == 0:
            seen += 1
            yield ('visit', n) + parse("".join(map(str, t)).rstrip("0"))
            if max_visits and seen >= max_visits:
                return
    yield ('end', max_steps)


def check(max_steps):
    ok = other = 0
    cur = (4, [])  # the tape at step 75 of the run from blank tape
    for ev in run(*cur, max_steps):
        if ev[0] != 'visit':
            print(ev)
            break
        nxt = (ev[2], ev[3])
        d = drain(*cur)
        if d is None:
            other += 1
        elif render(*d).rstrip("0") == render(*nxt).rstrip("0"):
            ok += 1
        else:
            print("MISMATCH", cur, nxt, d)
            return
        cur = nxt
    print(f"{ok} visits follow the drain step, {other} are other events (an empty counter in the way, or no "
          f"separator 1 left), no mismatch")


def halting(K, S):
    tot = h = 0
    for k in range(K + 1):
        for a0 in (2, 3, 4):
            for L in itertools.product(itertools.product((0, 1), range(S + 1)), repeat=k):
                tot += 1
                last = None
                visits = 0
                for ev in run(a0, [list(x) for x in L], 20000):
                    last = ev
                    visits += ev[0] == 'visit'
                if last[0] == 'halt':
                    h += 1
                    print(a0, list(L), "halts after", last[1], "steps,", visits, "visits")
    print(tot, "lists,", h, "halt")


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check(int(float(sys.argv[2])))
    else:
        halting(int(sys.argv[2]), int(sys.argv[3]))
