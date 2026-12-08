"""The random-residue model of the stack map (`phi` of py/stackmap.py, the same as lean/Stack.lean), and the chance of
leaving the covered stacks.

After each zero or carry event level 1 is rebuilt with a huge count of ones; trips then leave that count mod 3
(0, 1 or 2), which decides the next event.  The model takes this residue as uniform and independent of everything.
Residue 1 merges level 1 into level 2 (a pop): the new level 1 has level 2's small count of ones, so the next event is
then decided without chance.  Level 1's counts are kept symbolic (huge); the state of the model is the list of
levels above level 1.

  python3 py/odds.py mc RUNS EVENTS    Monte Carlo from the empty stack above level 1
  python3 py/odds.py chain BOUND       the exact chain on upper stacks of at most BOUND cells, solved for its
                                       stationary law (leaving the bound counts as a return to the empty stack):
                                       the chance per random event of a stack that is not covered, and the fewest
                                       random events that lead to one
"""
import os
import random
import sys
from collections import deque, Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stackmap import phi, why  # noqa: E402

BIG = 10 ** 40


def advance(n1, upper):
    """From level 1 = (n1, huge) and the upper levels, apply phi until level 1 is rebuilt (huge count of ones).
    Returns (new upper, None) or (None, reason) when a stack is not covered."""
    s = [(n1, BIG)] + list(upper)
    for _ in range(1000):
        out = phi(s)
        if out is None:
            return None, why(s)
        if out[0][0] >= BIG // 10:
            return tuple(out[1:]), None
        s = out
    raise RuntimeError("no rebuild")


def succ(upper):
    """The three random residues: list of (residue, new upper or None, reason)."""
    return [(x,) + advance(3 * BIG + x, upper) for x in range(3)]


def cells(upper):
    return sum(n + 2 * m + 1 for n, m in upper)


def mc(runs, events, seed=1):
    rnd = random.Random(seed)
    unc = Counter()
    first = []
    depth = Counter()
    for _r in range(runs):
        up = ()
        for e in range(events):
            x = rnd.randrange(3)
            new, reason = advance(3 * BIG + x, up)
            if new is None:
                unc[reason] += 1
                first.append(e)
                break
            up = new
            depth[len(up)] += 1
    tot = sum(depth.values()) + sum(unc.values())
    print(f"{runs} runs of up to {events} random events: {sum(unc.values())} left the covered stacks "
          f"({dict(unc)}); events simulated {tot}; upper depth histogram {dict(sorted(depth.items()))}")
    if unc:
        print("events before leaving: min", min(first), "mean %.0f" % (sum(first) / len(first)))
        print("hazard per random event about %.2e" % (sum(unc.values()) / tot))


def chain(bound):
    start = ()
    idx = {start: 0}
    states = [start]
    trans = []         # list of (i, j, p); j = -1: not covered
    q = deque([start])
    while q:
        u = q.popleft()
        i = idx[u]
        for x, new, reason in succ(u):
            if new is None:
                trans.append((i, -1, 1 / 3))
                continue
            if cells(new) > bound:
                new = start
            if new not in idx:
                idx[new] = len(states)
                states.append(new)
                q.append(new)
            trans.append((i, idx[new], 1 / 3))
    n = len(states)
    # stationary law of the chain where "not covered" restarts at the start state; hazard = mass flowing to -1
    pi = [0.0] * n
    pi[0] = 1.0
    for _it in range(20000):
        new = [0.0] * n
        for i, j, p in trans:
            new[0 if j < 0 else j] += pi[i] * p
        diff = sum(abs(a - b) for a, b in zip(new, pi))
        pi = new
        if diff < 1e-15:
            break
    hazard = sum(pi[i] * p for i, j, p in trans if j < 0)
    # fewest random events to a stack not covered
    dist = {0: 0}
    dq = deque([0])
    best = None
    out = {}
    for i, j, p in trans:
        out.setdefault(i, []).append(j)
    while dq:
        i = dq.popleft()
        for j in out.get(i, []):
            if j < 0:
                best = dist[i] + 1 if best is None else min(best, dist[i] + 1)
                continue
            if j not in dist:
                dist[j] = dist[i] + 1
                dq.append(j)
    print(f"bound {bound} cells: {n} upper stacks; chance per random event of a stack not covered {hazard:.3e}; "
          f"fewest random events to one: {best}; mean depth {sum(pi[i] * len(states[i]) for i in range(n)):.3f}")
    return states, trans, pi


if __name__ == "__main__":
    if sys.argv[1] == "mc":
        mc(int(sys.argv[2]), int(sys.argv[3]))
    elif sys.argv[1] == "chain":
        chain(int(sys.argv[2]))
