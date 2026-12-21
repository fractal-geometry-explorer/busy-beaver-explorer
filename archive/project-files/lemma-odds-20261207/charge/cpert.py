# cpert.py: lemma odds for "the charged pair is harmless" (1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---).
# Take the exact model state at the start of round R, add a charge of residue 1 or 2 to one pair (add 1 or 2 to the
# block n of group i, chosen at position POS from the right end), run the exact model (py/model.py) for up to
# MAXR rounds, and record whether it halts, and whether the charge goes away.
import sys, random, time
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py')
from model import jump, bounce_lean, START
from charge import charges
def advance(s, rounds_max, tmax=60):
    rounds, t0 = 0, time.time()
    while rounds < rounds_max:
        _, n0, G = jump(*s)
        r = bounce_lean(n0, G)
        if r[0] != 'next': return 'halt', rounds, s
        s = (r[1], r[2])
        if r[3] == 'E':
            rounds += 1
            if time.time() - t0 > tmax: break
    return 'ok', rounds, s
R, MAXR, TR, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
random.seed(seed)
_, _, s0 = advance(START, R, 10**9)
n0, G = s0
print('round', R, 'groups', len(G), 'real charges', charges(G))
out = {'halt': 0, 'ok': 0}
for t in range(TR):
    G2 = list(G); m = len(G2)
    k = len(G2)
    while k > 0 and G2[k-1] == (0, 0): k -= 1
    pos = random.randint(2, min(12, k - 1))       # position from the right of the charged group (>= 2: it has a right neighbour)
    i = k - pos
    d, n = G2[i]; add = random.choice((1, 2))
    G2[i] = (d, n + add)
    st, rr, s = advance((n0, G2), MAXR)
    out[st] += 1
    ch = charges(s[1])
    print('pos %2d add %d -> %s after %d rounds; charges then %s' % (pos, add, st, rr, ch[:3]))
    sys.stdout.flush()
print(out)
