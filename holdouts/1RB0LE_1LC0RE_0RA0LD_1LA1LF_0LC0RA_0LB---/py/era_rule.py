"""The layout after a change of era, in one rule (0LB and 0LE tables of merged_port.py), checked on runs.

usage (from this folder): python3 era_rule.py random [N [SEED]]   N random layouts, each run to the next full event
                          python3 era_rule.py run [CHANGES]       the changes of era of the real run (jumps of wordchain.py)

At a change of era with Z = 1^k let `ret` of merged_port.py give the chain t' after the return, and let N, lowest digit first,
begin 0^i d 2^j x with d = 1, 2 and x = 0, 1.  At the next full event
- these i + j + 2 digits are gone and the rest of N has gained 1 (from 2...2 to 0...0 with one digit more);
- new words stand in front of the words of t': K = k + 2 binary digits after a return in phase 1, k + 1 after phase 2 or 3, as
  Z = K if i = j = 0, else Z = 1 (j > 0) or 2 (j = 0) and then i + j words, all empty but two at most;
- if i + j is odd every word changes its role (Q or P), so the end of the chain changes too: a last P of width w > 0
  becomes a Q of width w - 1 and an empty P, and an empty last P after a Q of width w becomes one P of width w + 1.
Where the rule fails (the cases looked at), the chain is so short that it fills again before the next full event.  So the
number of binary
digits grows by a constant, and a run of zeros or twos at the low end of N adds one word per digit."""
import random
import sys
from collections import Counter

import merged_port
import wordchain
from layout_halts import TABLES


def front(i, j, K):
    if i == j == 0:
        return [K]
    if j == 0:
        return [2] + [0] * (i - 1) + [K - 2]
    if i == 0:
        return [1] + [0] * (j - 1) + [K - 1]
    return [1] + [0] * (j - 1) + [1] + [0] * (i - 1) + [K - 2]


def after(f, digits, k, t):
    """(rest of N + 1 as a number, 0 if it is full, widths of the words), or None if the unit does not return or N is too short"""
    if f.item(t)[0] != 'r':
        return None
    w, t2 = f.ret(t)[1:]
    s = ''.join(map(str, digits))
    i = len(s) - len(s.lstrip('0'))
    r = s[i + 1:]
    j = len(r) - len(r.lstrip('2'))
    c = i + j + 2
    if len(s) <= c:
        return None
    words = [len(x) for it in t2 for x in it]
    if (i + j) % 2:
        words[-2:] = [words[-2], words[-1] - 1, 0] if words[-1] else [words[-2] + 1]
    return (sum(int(d) * 3 ** n for n, d in enumerate(s[c:])) + 1) % 3 ** (len(s) - c), front(i, j, k + (2 if w else 1)) + words


def follow(sim, n, nw, words):
    sim.load(wordchain.tape_left(n, nw), wordchain.tape_right(words))
    while True:
        r = sim.run_to_event(10 ** 6)[0]
        if not r or r == 'HALT':
            return None
        n, nw, tok = r
        w = wordchain.parse_words(tok)
        if w:
            return n, [len(x) for x in w]


def rand(n=3000, seed=1):
    for M in TABLES:
        f, sim, g, count, bad = merged_port.Fn(M), wordchain.Sim(wordchain.ptab(M)), random.Random(seed), Counter(), []
        while sum(count.values()) < n:
            def word(lo):
                return g.choice([[], [], [0], [1, 0]]) + [1] * g.randint(lo, 5)
            t = [(word(0), word(0)) for _ in range(g.randint(1, 4))]
            t[-1] = (t[-1][0], word(4))
            k = g.randint(1, 4)
            low = [0] * g.choice([0, 0, 0, 1, 2, 3]) + [g.choice([1, 2])] + [2] * g.choice([0, 0, 0, 1, 2, 3]) + [g.choice([0, 1])]
            digits = low + [g.randint(0, 2) for _ in range(4)] + [1]
            want = after(f, digits, k, tuple(t))
            if want is None:
                continue
            got = follow(sim, sum(d * 3 ** i for i, d in enumerate(digits)), len(digits), [[1] * k] + [x for it in t for x in it])
            count[got == want] += 1
            if got != want:
                bad.append((digits, k, t, want, got))
        print(M, n, 'random layouts:', dict(count), *bad[:4], sep='\n  ')


def run(changes=400):
    for M in TABLES:
        f, sim, count, want, bad = merged_port.Fn(M), wordchain.Sim(wordchain.ptab(M)), Counter(), None, []
        while sum(count.values()) < changes:
            n, nw, tok = sim.run_to_event(10 ** 9)[0]
            words = wordchain.parse_words(tok)
            if not words:
                continue
            if want is not None:
                got = (n, [len(x) for x in words])
                count['not a return' if want == 0 else got == want] += 1
                if want and got != want:
                    bad.append((want, got))
                want = None
            j, last = wordchain.jump(words)
            if not j:
                continue
            n, nw = wordchain.add_n(n, nw, j)
            want = after(f, [n // 3 ** i % 3 for i in range(nw)], len(last[0]), tuple((list(q), list(p)) for q, p in zip(last[1::2], last[2::2]))) or 0
            sim.load(wordchain.tape_left(n, nw), wordchain.tape_right(last))
        print(M, changes, 'changes of era:', dict(count), *bad[:4], sep='\n  ')


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    {'random': rand, 'run': run}[sys.argv[1]](*map(int, sys.argv[2:]))
