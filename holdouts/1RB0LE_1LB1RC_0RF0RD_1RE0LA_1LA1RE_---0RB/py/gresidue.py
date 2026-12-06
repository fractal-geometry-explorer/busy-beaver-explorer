"""No residue invariant for the recursion G (leads-50-20261206 item 5: a negative result).

With z = x + 4 the recursion of greduce.py reads H(z) = G(z - 4) + 4:
    H(z) = 3(z + 1)/2                      z odd
    H(z) = z - 4 + H(H(z/2) + 1)           z even, z >= 12;  H(6) = 14, H(8) = halt, H(10) = loop
An argument z = u * 2^a (u odd) halts iff u = 1 and loops iff u = 5 (greduce.py, lean/Reduce.lean).

The hoped-for proof was a residue set: a set S of classes mod N that contains every argument the run from P(5)
reaches and no power of 2 (b >= 3).  This script refutes that for every modulus it tests, from real data:

  1. `args`: for every N | L (L = lcm(1..100) * 2^30) up to 65,535 it finds a reachable argument z with
     z = 2^b mod N for some b >= 3, so any set of classes mod N containing the run's arguments contains a halt.
  2. `odd`:  the sharper form with a condition on the odd part.  Every z = u * 2^a reads the same tower of
     sub-arguments w_j(u) = u*2^j - 3 + H(w_(j-1)) whatever a is, so z halts iff a >= h(u), the first level whose
     tower call halts.  `tower` lists h(u) for small u (1, 9, 17, 21, 41, ... halt already at a = 1).  For every odd
     N | L below 20,000 the script finds a reachable (u mod N, a) equal to (u_h mod N, a') with a' >= h(u_h).

So the halt condition is not a congruence: arguments are equidistributed mod 2^k and mod small odd m, and what
keeps the run from halting is size (odd parts of hundreds of bits never come down to the small u that halt).

Usage:  python3 gresidue.py [rounds=690]      (about 5 minutes; 690 rounds = 248,045 distinct residues)
"""
import math, sys, threading
from functools import reduce

sys.setrecursionlimit(1000000)
L = reduce(lambda a, b: a * b // math.gcd(a, b), range(1, 101)) << 30


class Halt(Exception):
    pass


class Loop(Exception):
    pass


class Fuel(Exception):
    pass


fuel = [None]


def H(z, seen=None):
    if fuel[0] is not None:
        fuel[0] -= 1
        if fuel[0] < 0:
            raise Fuel
    if z & 1:
        return 3 * (z + 1) >> 1
    a = (z & -z).bit_length() - 1
    u = z >> a
    if u == 1:
        raise Halt
    if u == 5:
        raise Loop
    v, j = (14, 2) if u == 3 else (3 * (u + 1) >> 1, 1)
    while j <= a:                          # levels z = u * 2^j, j = bottom..a
        w = v + 1
        if seen is not None:
            seen.add(w % L)
        v = (u << j) - 4 + H(w, seen)
        j += 1
    return v


def tower(u, J=40, budget=200000):
    """('H' | 'L', h) if z = u * 2^a halts / loops exactly when a >= h (h <= J); None if not seen."""
    v, j = (14, 2) if u == 3 else (3 * (u + 1) >> 1, 1)
    for _ in range(J):
        fuel[0] = budget
        try:
            v = (u << j) - 4 + H(v + 1)
        except Halt:
            return 'H', j
        except Loop:
            return 'L', j
        except (Fuel, RecursionError):
            return None
        finally:
            fuel[0] = None
        j += 1
    return None


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 690
    R, n = {9}, 5
    for _ in range(rounds):
        n = H(n + 4, R) - 4
        R.add((n + 4) % L)
    print(f'{rounds} rounds: n has {n.bit_length()} bits; {len(R)} distinct arguments mod L')
    R = list(R)
    Ns = [N for N in range(2, 65536) if L % N == 0]
    bad = [N for N in Ns if not any(r % N in {pow(2, b, N) for b in range(3, 80)} for r in R)]
    print(f'args: {len(Ns)} moduli N | L, N <= {Ns[-1]}; moduli with no reachable argument in a 2^b class: {bad}')
    T = {u: tower(u) for u in range(3, 4000, 2) if u != 5}
    halts = [(u, t[1]) for u, t in T.items() if t and t[0] == 'H'] + [(1, 3)]
    print('tower: odd u < 4000 halting at a >= h:', len(halts), 'e.g.', sorted(halts)[:12])
    reach = [(r, (r & -r).bit_length() - 1) for r in R if r % 2 == 0 and r % (1 << 30)]
    Ns = [N for N in range(3, 20000, 2) if L % N == 0]
    bad = []
    for N in Ns:
        hs = {}
        for u, h in halts:
            hs[u % N] = min(h, hs.get(u % N, h))
        if not any(hs.get(r * pow(2, -a, N) % N, 99) <= a for r, a in reach):
            bad.append(N)
    print(f'odd: {len(Ns)} odd moduli N | L, N <= {Ns[-1]}; moduli separating the run from the halting (u, a): {bad}')


if __name__ == '__main__':
    threading.stack_size(1 << 29)
    t = threading.Thread(target=main)
    t.start()
    t.join()
