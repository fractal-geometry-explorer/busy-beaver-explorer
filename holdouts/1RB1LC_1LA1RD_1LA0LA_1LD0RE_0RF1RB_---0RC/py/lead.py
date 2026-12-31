"""Three short counter strings lead later tapes of the machine to a halt.

From V: send the string 1 at every rebuild until the word is runs of 5 only (`a` rebuilds; its first two runs and the last
run 6 aside), then 11 once, then 1 again (`b` rebuilds) until the string 1110110101 gives a tape that halts.
The machine itself has other strings there.

`tapes E0 E1`     from the machine's own V_E0 .. V_E1 (V2 .. V17: under a minute)
`random N SEED`   from N random words of up to 40 odd runs (1 .. 13) before a last run of 6
`length E SEED SECONDS`  other strings only: each exactly as long as the string the count asks for at that rebuild
                  (a repeated pattern and a free tail, chosen at random); looks for a halt from V_E
"""
import random
import sys
import time
import raw_material as RM
import rebuild as R
import shield

ONE, MARK, GUN = (1,), (1, 1), (1, 1, 1, 0, 1, 1, 0, 1, 0, 1)


def fives(w):
    return all(r == 5 for r in w[2:-1]) and w[-1] == 6


def lead(w):
    """(result, a, b, last word)"""
    a = b = 0
    while not fives(w):
        right = RM.right_side(w)
        if right is None:
            return 'halts before the row of 5s is made', a, b, w
        w, a = RM.next_v(right, ONE), a + 1
    w = RM.next_v(RM.right_side(w), MARK)
    while True:
        right = RM.right_side(w)
        if right is None:
            return 'halts before the last string', a, b, w
        x = RM.next_v(right, GUN)
        if RM.right_side(x) is None:
            return 'halt', a, b, x
        w, b = RM.next_v(right, ONE), b + 1
        if fives(w):
            return 'marker lost', a, b, w


def cmd_tapes(e0, e1):
    for e in range(e0, e1 + 1):
        v = shield.v(e)
        res, a, b, w = lead(v)
        print('V%d (%d runs): %s, a = %d, b = %d, last tape %s' % (
            e, len(v), res, a, b, ' '.join(map(str, w)) if len(w) < 30 else '.. ' + ' '.join(map(str, w[-8:]))), flush=True)


def cmd_random(n, seed):
    rnd, count = random.Random(seed), {}
    for _ in range(n):
        w = [rnd.choice([1, 3, 5, 5, 7, 9, 11, 13]) for _ in range(rnd.randint(1, 40))] + [6]
        k = lead(w)[0]
        count[k] = count.get(k, 0) + 1
    print(count)


def true_length(m):
    """Digits of the m-th string that starts and ends in 1 and has no two 0s in a row (1, 1, 2, 3, 5, .. of each length)."""
    n, a, b = 1, 1, 1
    m -= 1
    while m > 0:
        n, m, a, b = n + 1, m - b, b, a + b
    return n


def string(n, pattern, tail):
    if len(tail) < n:
        tail = (pattern * n)[:n - len(tail)] + tail
    return tuple(shield.fix(list(tail[-n:])))


def cmd_length(e, seed, seconds):
    rnd, t0, v, tries, nearest = random.Random(seed), time.time(), shield.v(e), 0, 10 ** 9
    tails = [d for k in range(1, 11) for d in RM.strings(k)]
    fills = [d for d in tails if len(d) < 8 and 0 in d]
    while time.time() - t0 < seconds:
        for cache in (shield.X.CC._thr, R._THRU, R._PROF):
            cache.clear()
        w, own = v, (rnd.choice(fills), rnd.choice(tails[:20]))
        for _ in range(14):
            _, cells, top, m = R.situation(w, ('', 'B'))
            n, right = true_length(m), (list(cells), list(top))
            for _ in range(12):
                d = string(n, rnd.choice(fills), rnd.choice(tails))
                x = RM.next_v(right, d)
                if max(x) > 150:        # too slow for the calculator
                    continue
                tries += 1
                if RM.right_side(x) is None:
                    print('halt from V%d, last string' % e, ''.join(map(str, d)), 'tape', *x)
                    return
                nearest = min(nearest, shield.X.damage(x, ('', 'B')))
            w = RM.next_v(right, string(n, *own))
            if len(w) > 300 or max(w) > 150 or RM.right_side(w) is None:
                break
    print('V%d: no halt with %d last strings of the true length; fewest undamaged runs %d' % (e, tries, nearest))


if __name__ == '__main__':
    {'tapes': cmd_tapes, 'random': cmd_random, 'length': cmd_length}[sys.argv[1]](*map(int, sys.argv[2:]))
