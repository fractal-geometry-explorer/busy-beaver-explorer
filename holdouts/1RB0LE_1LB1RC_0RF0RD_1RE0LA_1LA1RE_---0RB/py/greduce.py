"""The rounds of 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB as one recursion (proved in lean/Reduce.lean).

From P(n) (n >= 5) the machine reaches P(G(n)), where

    G(x) = (3x + 7) / 2              x odd
    G(2) = 10,  G(4) = halt,  G(6) = endless loop ((q, r) = (2, 3), lean/Loop.lean)
    G(x) = x + G(1 + G(x/2 - 2))     x even, x >= 8

G(x) is what one level of the stack recursion, started at E(S, p, x, 1), adds to p before it merges: the inner call
is the pushed sub-problem, the outer one the work after the pop.  With z = x + 4 the descent x -> x/2 - 2 is z -> z/2,
so an even argument x with x + 4 = u * 2^a (u odd) descends a levels to the odd bottom u - 4, and

    the evaluation halts   iff some argument has x + 4 = 2^a      (u = 1, reaches G(4))
    it loops forever       iff some argument has x + 4 = 5 * 2^a  (u = 5, reaches G(6))

whichever comes first.  This file evaluates G that way (the descent unrolled), checks it against py/model.py, and
measures how often a round from a random P(n) halts.  The long hunt is c/ghunt.c (same algorithm, GMP, checkpoints).

Usage:
  python3 greduce.py check 400       the first 400 rounds agree with model.run_P (about 30 s)
  python3 greduce.py far 1500        follow the orbit from P(5), one line per round with a large recursion
  python3 greduce.py frac 2000       halt / loop fraction of one round from random P(n), by digits of n
"""
import os, random, sys
sys.set_int_max_str_digits(0)
sys.setrecursionlimit(1000000)


class Halt(Exception):
    pass


class Loop(Exception):
    pass


calls = [0]


def G(x):
    calls[0] += 1
    if x & 1:
        return (3 * x + 7) >> 1
    if x == 2:
        return 10
    z = x + 4
    a = (z & -z).bit_length() - 1
    u = z >> a
    if u == 1:
        raise Halt(x)
    if u == 5:
        raise Loop(x)
    if u == 3:                       # the descent ends at G(2) = 10
        v, k = 10, a - 2
    else:                            # the descent ends at the odd bottom u - 4
        v, k = (3 * (u - 4) + 7) >> 1, a - 1
    while k >= 0:                    # y_k = u * 2^(a-k) - 4; v = y_k + G(1 + v)
        v = (u << (a - k)) - 4 + G(1 + v)
        k -= 1
    return v


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    K = int(float(sys.argv[2])) if len(sys.argv) > 2 else 400
    if cmd == 'check':
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import model
        A = []
        model.run_P(5, 51, maxops=10**12, onP=lambda v, t: A.append(v), maxP=K)
        n, B = 5, []
        for _ in range(K):
            n = G(n); B.append(n)
        print('rounds', K, 'agree' if A == B else 'DIFFER', '; n has', n.bit_length(), 'bits')
        sys.exit(0 if A == B else 1)
    elif cmd == 'far':
        n = 5
        for i in range(1, K + 1):
            c0 = calls[0]
            n = G(n)
            if calls[0] - c0 > 1000 or i == K:
                print('round', i, 'n has', n.bit_length(), 'bits,', calls[0] - c0, 'calls', flush=True)
        print('no halt and no loop in', K, 'rounds')
    elif cmd == 'frac':
        random.seed(1)
        for d in [6, 8, 10, 12, 15, 20]:
            c = {'next P': 0, 'halt': 0, 'loop': 0, 'too deep': 0}
            for _ in range(K):
                n = random.randrange(10 ** (d - 1), 10 ** d)
                try:
                    G(n); c['next P'] += 1
                except Halt: c['halt'] += 1
                except Loop: c['loop'] += 1
                except RecursionError: c['too deep'] += 1
            print(d, 'digits:', c, flush=True)
