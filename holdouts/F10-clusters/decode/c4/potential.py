# A quantity that no trip decreases (README, "Towards the two bounds").
# For the list R right of the counter: Omega = ones - zeros + 2*(pairs with finitely many zeros) - 2*(pairs with exactly one zero).
# Checks on the pair model that every trip leaves Omega the same or larger, and tallies the changes.
# usage: potential.py NVISITS
import sys, collections
from pairmodel import trip, INF
from visits import pairs, nextvisit
def omega(P):
    return sum(n for n, z in P) - sum(z for n, z in P if z != INF) + 2 * sum(1 for n, z in P if z != INF) - 2 * sum(1 for n, z in P if z == 1)
cur = [0] + [1] * 11 + [0, 0] + [1] * 3
for v in range(4, 60): cur = nextvisit(cur)
P = [list(x) for x in pairs(cur[1:])]
H = collections.Counter(); ntr = 0
for v in range(60, int(sys.argv[1])):
    assert P[0][1] == 2 and P[1] == [1, 2] and P[0][0] % 2 == 1
    T = (P[0][0] + 1) // 2; R = [[P[2][0] + 5, P[2][1]]] + [list(x) for x in P[3:]]
    o = omega(R)
    for _ in range(T):
        trip(R); o2 = omega(R); H[o2 - o] += 1; o = o2; ntr += 1
    P = R
print(ntr, 'trips; change of Omega per trip:', sorted(H.items()))
