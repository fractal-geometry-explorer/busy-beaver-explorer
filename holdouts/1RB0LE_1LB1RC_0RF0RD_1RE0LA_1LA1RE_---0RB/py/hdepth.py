"""The halting depth h(u) of the recursion G (leads-50-20261207 item 23).

With z = x + 4, the recursion of greduce.py reads H(z) = G(z - 4) + 4:
    H(z) = 3(z + 1)/2                      z odd
    H(z) = z - 4 + H(H(z/2) + 1)           z even;  H(6) = 14, z = 2^a halts, z = 5 * 2^a loops forever
For odd u the arguments u * 2^j form a tower: T_u(j) = H(u * 2^j) = u * 2^j - 4 + H(T_u(j-1) + 1), the same for every
a.  So z = u * 2^a halts iff a >= h(u), the first level whose sub-call halts (lean/Depth.lean proves that halting
and looping are upward closed in a).  This file memoizes the towers by odd part (each tower is computed once), and

  python3 hdepth.py table N [J] [F]     h(u) for odd u < N, up to level J (40), fuel F (20000) tower levels per u
  python3 hdepth.py sample B M [F]      P(h(u) <= a), a = 1..8, for M random odd u of B bits
  python3 hdepth.py orbit R             every odd part of at most 40 bits met by the first R rounds from P(5), with
                                        its h and the margin h(u) - a (all > 0, else the machine would halt)

Kinds: H (halts at level h), L (meets 5 * 2^a: proved endless loop), C (the tower needs itself: endless recursion),
'-' (no stop up to level J), '?' (fuel ran out).
"""
import random, sys, threading
from collections import Counter
sys.setrecursionlimit(10 ** 7)
sys.set_int_max_str_digits(0)


class Halt(Exception): pass
class Loop(Exception): pass
class Cyc(Exception): pass
class Fuel(Exception): pass


T, S, busy, fuel, seen = {}, {}, {}, [0], {}
EXC = {'H': Halt, 'L': Loop, 'C': Cyc}


def base(u):
    return 1 if u == 3 else 0


def ext(u, a):
    """T_u(a), extending the tower as needed; raises Halt / Loop / Cyc if the tower stops at a level <= a."""
    st = S.get(u)
    if st and st[1] <= a:
        raise EXC[st[0]]
    t = T.get(u)
    if t is None:
        t = T[u] = [14] if u == 3 else [3 * (u + 1) >> 1]
    while base(u) + len(t) - 1 < a:
        j = base(u) + len(t)
        if u in busy:                       # level a of u is needed while level j <= a of u is being computed
            raise Cyc
        busy[u] = j
        try:
            fuel[0] -= 1
            if fuel[0] < 0:
                raise Fuel
            w = H(t[-1] + 1)
        except Halt:
            S[u] = ('H', j); raise
        except Loop:
            S[u] = ('L', j); raise
        except Cyc:
            S[u] = ('C', j); raise
        finally:
            del busy[u]
        t.append((u << j) - 4 + w)
    return t[a - base(u)]


def H(z):
    if z & 1:
        return 3 * (z + 1) >> 1
    a = (z & -z).bit_length() - 1
    u = z >> a
    if u.bit_length() <= 40 and seen.get(u, -1) < a:
        seen[u] = a
    if u == 1:
        raise Halt
    if u == 5:
        raise Loop
    return ext(u, a)


def h(u, J=40, F=20000):
    fuel[0] = F
    try:
        ext(u, J)
        return ('-', J)
    except (Halt, Loop, Cyc):
        return S[u]
    except (Fuel, RecursionError):
        busy.clear()
        return ('?', base(u) + len(T[u]))


def trim():
    if len(T) > 200000:
        T.clear(); S.clear()


def main():
    cmd = sys.argv[1]
    if cmd == 'table':
        N = int(float(sys.argv[2])); J = int(sys.argv[3]) if len(sys.argv) > 3 else 40
        F = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
        for u in range(3, N, 2):
            if u != 5:
                k, l = h(u, J, F); print(u, k, l); trim()
    elif cmd == 'sample':
        B, M = int(sys.argv[2]), int(sys.argv[3]); F = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
        rnd = random.Random(B); res = []
        for _ in range(M):
            u = rnd.getrandbits(B - 1) | (1 << (B - 1)) | 1
            res.append(h(u, 8, F)); trim()
        c = Counter(l for k, l in res if k == 'H')
        print(B, M, 'P(h<=a), a=1..8:', [round(sum(c[j] for j in range(1, a + 1)) / M, 5) for a in range(1, 9)],
              dict(Counter(k for k, _ in res)))
    elif cmd == 'orbit':
        R = int(sys.argv[2]); n = 5; fuel[0] = 10 ** 18
        for _ in range(R):
            n = H(n + 4) - 4
        print(f'{R} rounds; odd parts <= 40 bits met: {len(seen)}')
        req = dict(seen)
        rows = []
        for u, a in req.items():
            k, l = h(u, 40, 200000)
            rows.append((l - a if k in 'HLC' else 99, u, a, k, l))
        for m, u, a, k, l in sorted(rows)[:20]:
            print(f'u={u} a={a} {k} at level {l}' + (f' margin {m}' if m < 99 else ''))


if __name__ == '__main__':
    threading.stack_size(1 << 30)
    t = threading.Thread(target=main); t.start(); t.join()
