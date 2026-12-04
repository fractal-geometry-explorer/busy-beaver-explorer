"""Iterate the exact left-end round map (leacc.Engine) from blank tape.

usage: python3 orbit.py MACHINE LQ WORD ROUNDS SECONDS [out.pkl [table.txt]]
Prints progress, the final shape, the exact step count's size and digest; saves (rounds, cfg, steps) to out.pkl and
the table of affine pieces met (one per cut-down key) to table.txt.
"""
import sys, time, math, hashlib, pickle, collections, os
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leacc import Engine, first_visit
M, LQ, W, R, TL = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
out = sys.argv[6] if len(sys.argv) > 6 else None
tab = sys.argv[7] if len(sys.argv) > 7 else None
E = Engine(M, LQ, W, T=16, P=2, maxst=10**8)
c, steps = first_visit(E)
t0 = time.time(); maxlen = 0; i = 0; use = collections.Counter(); minfirst = None
def l10(x): return x.bit_length() * math.log10(2) if x > 0 else 0
while i < R and time.time() - t0 < TL:
    use[(c[0], c[1], c[2], E.cut(c[3]))] += 1
    n = E.nxt(c)
    if n[0] != 'ok':
        print('STOP', i, n[0], n[1], c[2], [x.bit_length() for x in c[3]]); break
    steps += n[2]; c = n[1]; i += 1
    maxlen = max(maxlen, len(c[3]))
    if i % 50000 == 0:
        print(i, 'len', len(c[3]), 'maxlen', maxlen, 'log10 max count %.0f' % l10(max(c[3])),
              'log10 steps %.1f' % l10(steps), round(time.time() - t0), 'keys', len(E.cache), flush=True)
print('rounds', i, 'log10 steps %.3f' % l10(steps), 'maxlen', maxlen, 'keys', len(E.cache))
print('final shape', c[2], 'log10 counts', [round(l10(x), 1) for x in c[3]])
print('steps: bits', steps.bit_length(), 'leading digits', str(steps)[:12] if steps.bit_length() < 2000000 else '?',
      'sha256(hex)', hashlib.sha256(hex(steps).encode()).hexdigest()[:16])
if out:
    pickle.dump((M, i, c, steps), open(out, 'wb'))
if tab:
    with open(tab, 'w') as f:
        f.write('# affine pieces of the round map of %s (left-end state %s, word %s, T=%d, P=%d)\n' % (M, LQ, W, E.T, E.P))
        f.write('# key: (head offset, state, separators, counts cut to T+(n-T)%%P); uses in this run\n')
        f.write('# next counts = c0 + sum_i g_i * (n_i - key_i)/P\n')
        for k, v in sorted(E.cache.items(), key=lambda kv: -use[kv[0]]):
            st, c0, s0, grads, sg, sh = v
            f.write('%d\t%r\t%s\t%r\t%r\n' % (use[k], k, st, c0, grads))
