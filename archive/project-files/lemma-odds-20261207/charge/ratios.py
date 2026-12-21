# ratios.py: in the real run, the race margin n_i / (3 n_(i+1)) of every neighbouring pair of groups (a charge on
# group i halts the model iff group i runs out first, i.e. iff this ratio is below 1, while the decrement rates hold).
import sys, math
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py')
from model import jump, bounce_lean, START
from charge import charges
s, rounds = START, 0
marks = set(int(x) for x in sys.argv[1:])
while rounds <= max(marks):
    _, n0, G = jump(*s)
    r = bounce_lean(n0, G); s = (r[1], r[2])
    if r[3] == 'E':
        rounds += 1
        if rounds in marks:
            G = [g for g in s[1]]
            while G and G[-1] == (0, 0): G.pop()
            m = len(G); rs = []
            for i in range(m - 2):   # the last group loses 2, not 1, per round; skip the last pair
                a, b = G[i][1], G[i + 1][1]
                if b > 0: rs.append((math.log10(a) - math.log10(3 * b) if a > 0 else -99, i, m - i))
            rs.sort()
            below = sum(1 for x in rs if x[0] < 0)
            print('round %d groups %d pairs %d below-1 %d  min log10 ratio %s  median %.2f  charges %s' % (
                rounds, m, len(rs), below, ['%.2f@pos%d' % (x[0], x[2]) for x in rs[:4]], rs[len(rs)//2][0], charges(G)))
            sys.stdout.flush()
