"""General merger table.  Tape at a sample point:
  0^inf D> (1000)^(x+L) [W0 (1000)^f]  W1 (1000)^g W2 (1000)^h W3 (1000)^(z+6) 1001 (1000)^(u+6) R
f: 'none' (no W0), a number, or sN (symbolic, >= N).  h: number or sN.  Runs sweeps until the ordinary form.
usage: mtab2.py MACHINE F H GAPS L  -> one line per (W0,W1,W2,W3) case that is not STD, and a count."""
import sys, itertools
from collections import Counter
sys.path.insert(0, '/home/user/w')
from mtab import P, sweeps, symtm, Machine
def blk(v, var):
    if v.startswith('s'): return '1000 ' * int(v[1:]) + f'(1000)^{var} '
    return '1000 ' * int(v)
if __name__ == '__main__':
    m = Machine.parse(sys.argv[1]); F = sys.argv[2]; H = sys.argv[3]; gaps = [int(v) for v in sys.argv[4].split(',')]; L = int(sys.argv[5])
    w0s = [None] if F == 'none' else range(6)
    cnt = Counter(); out = []
    for g in gaps:
        for a, p, q, r in itertools.product(w0s, range(6), range(6), range(6)):
            pre = '' if a is None else f"{P[a]} {blk(F, 'v')}"
            s = (f"0^inf D> {'1000 ' * L}(1000)^x {pre}{P[p]} {'1000 ' * g}{P[q]} {blk(H, 'y')}{P[r]} "
                 f"1000 1000 1000 1000 1000 1000 (1000)^z 1001 1000 1000 1000 1000 1000 1000 (1000)^u R")
            res = sweeps(m, symtm.Config.parse(s), 400)
            cnt[res[0]] += 1
            if res[0] != 'STD':
                print(res[0], res[1], '|', '-' if a is None else P[a], F, P[p], g, P[q], H, P[r], '|', res[2][-1] if res[2] else '', flush=True)
    print('COUNT', sys.argv[1:], dict(cnt), flush=True)
