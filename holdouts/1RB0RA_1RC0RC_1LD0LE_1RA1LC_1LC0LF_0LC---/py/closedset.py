"""Search for a set of round words that the round map keeps and on which Lambda < 2 (README, "Next steps" 1).

The result so far is a description of what such a set has to contain, not the set itself (CLOSEDSET.md).

usage: python3 closedset.py counter N     words V^n K Q K^(n-2): Lambda = 1 + 2^-n, but about 1.39 one round later
       python3 closedset.py staircase N   N random staircase words; checks next(next(u)) starts with V + prefix
       python3 closedset.py frozen N      rounds 8..N-1 of the run: the 2-periodic prefix, the floor of the rest,
                                          and the losing tokens below relative exponent 20 (only three, all in the head)
       python3 closedset.py perturb N     N copies of round 16 with random K<->Q flips beyond the head, 14 rounds each:
                                          (Lambda - 1) * 2^a
       python3 closedset.py random N      N random balanced words, 20 rounds each: how many die
       python3 closedset.py sawtooth R    a staircase head with a sawtooth (V K)^k under it, R rounds
"""
import random
import sys

from potential import lam, mids
from roundmap import formulas


def nxt(u):
    """The next round word, or None when the round is not defined (roundmap.formulas asserts its conditions)."""
    try:
        return formulas(u)[3]
    except AssertionError:
        return None


def lead(u):
    return len(u) - len(u.lstrip('V'))


def heights(u):
    h, out = 0, [0]
    for c in u:
        h += 1 if c == 'V' else -1
        out.append(h)
    return out


def random_dyck(n):
    """A uniform Dyck path of semilength n (cycle lemma), V up, D down."""
    s = ['V'] * n + ['D'] * (n + 1)
    random.shuffle(s)
    h = mn = mi = 0
    for i, c in enumerate(s):
        h += 1 if c == 'V' else -1
        if h < mn:
            mn, mi = h, i + 1
    s = s[mi:] + s[:mi]
    return s[:-1]


def main():
    cmd, k = sys.argv[1], int(sys.argv[2])
    if cmd == "counter":
        for n in range(3, k):
            u = 'V' * n + 'KQ' + 'K' * (n - 2)
            s0 = lam(u)[0]
            s1 = lam(nxt(u))[0]
            print(n, "Lambda %.6f -> %.6f" % (float(s0), float(s1)))
    elif cmd == "staircase":
        random.seed(5)
        bad = 0
        for _ in range(k):
            a, m = random.randint(2, 12), random.randint(1, 6)
            ks = [random.randint(2, 8) for _ in range(m)]
            pre = 'V' * a + ''.join(random.choice('KQ') + 'V' * j for j in ks)
            u = pre + ''.join(random.choice('KQ') for _ in range(heights(pre)[-1]))
            u1 = nxt(u)
            u2 = nxt(u1) if u1 else None
            if u2 is None or not u2.startswith('V' + pre):
                bad += 1
                print("fails:", u)
        print(k, "random staircases,", bad, "where next(next(u)) does not start with V + prefix")
    elif cmd == "frozen":
        us = ['VKQ']
        for _ in range(k + 2):
            us.append(nxt(us[-1]))
        for r in range(8, k):
            u = us[r]
            a = lead(u)
            x, y = 'V' + us[r], us[r + 2]
            p = 0
            while p < min(len(x), len(y)) and x[p] == y[p]:
                p += 1
            H = heights(u)
            last = u.rfind('V')
            floor = min(H[p:last + 1]) - a if p <= last else None
            xs, mode, ns, _ = formulas(u)
            m = mids(u, xs)
            h = c = 0
            low = []
            for j in range(len(u)):
                left = mode[j + 1]
                lose = (m[j] == 'V' and left == 'B') or (m[j] == 'K' and left == 'A')
                if lose and h + 3 * c - a < 20:
                    low.append(h + 3 * c - a)
                if m[j] != 'V' and left == 'B':
                    c += 1
                h += 1 if u[j] == 'V' else -1
            print(r, "a", a, "prefix kept two rounds later:", p - a, "tokens after V^a, up to relative height",
                  H[p] - a, "| floor of the rest:", floor, "| losses below 2^-(a+20) at relative exponents", low,
                  flush=True)
    elif cmd == "perturb":
        random.seed(1)
        base = 'VKQ'
        for _ in range(16):
            base = nxt(base)
        for t in range(k):
            w = list(base)
            nf = random.choice([1, 3, 10, 50, 200])
            idx = [i for i in range(60, len(w)) if w[i] != 'V']
            for i in random.sample(idx, min(nf, len(idx))):
                w[i] = 'K' if w[i] == 'Q' else 'Q'
            u = ''.join(w)
            vals = []
            for _ in range(14):
                s, _h = lam(u)
                vals.append(float((s - 1) * 2 ** lead(u)))
                u = nxt(u)
                if u is None:
                    break
            print(t, nf, "flips:", "dies" if u is None else "alive", "max (Lambda-1)*2^a = %.4f" % max(vals),
                  flush=True)
    elif cmd == "random":
        random.seed(2)
        dead = 0
        for _ in range(k):
            s = random_dyck(random.randint(1, 40))
            u = 'V' + ''.join(c if c == 'V' else random.choice('KQ') for c in s) + random.choice('KQ')
            for _r in range(20):
                u = nxt(u)
                if u is None:
                    dead += 1
                    break
        print(k, "random balanced words, 20 rounds each:", dead, "die")
    elif cmd == "sawtooth":
        for teeth in (0, 10, 30):
            u = 'V' * 12 + 'Q' + 'V' * 8 + 'VK' * teeth + 'VVV'
            u += 'Q' * heights(u)[-1]
            row = []
            for r in range(k):
                s, _h = lam(u)
                row.append("%.3f" % float((s - 1) * 2 ** lead(u)))
                u = nxt(u)
                if u is None:
                    row.append("dies")
                    break
            print(teeth, "teeth: (Lambda-1)*2^a per round:", " ".join(row), flush=True)


if __name__ == "__main__":
    main()
