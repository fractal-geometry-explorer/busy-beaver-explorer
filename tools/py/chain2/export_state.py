"""convert an lrdeep.py checkpoint (state.pkl) into a chain2x checkpoint (state.txt); events.txt and cuts.txt are
already in the same format.  usage: python3 export_state.py SRC_DIR DST_DIR [--mirror]"""
import pickle, sys, os, shutil
src, dst = sys.argv[1], sys.argv[2]; mir = '--mirror' in sys.argv
st = pickle.load(open(os.path.join(src, 'state.pkl'), 'rb'))
os.makedirs(dst, exist_ok=True)
L = ['chain2x-state 1', 'm ' + st['m'], 'mirror %d' % mir, 't %d' % st['t'], 'h %d' % st['h'], 'q %d' % st['q'],
     'halted ' + ('-' if st['halted'] is None else str(st['halted'])),
     'tape %d %s' % (len(st['tape']), ' '.join(map(str, st['tape'])))]
g = st.get('eng')
if g:
    L.append('eng %d %s %d' % (g['b'], ' '.join(str(g['core'].get(i, -1)) for i in range(6)), len(g['rho'])))
    for d in g['rho']: L.append(' '.join(str(d.get(i, -1)) for i in range(6)))
else:
    L.append('eng -')
s = st.get('search')
if s:
    (t, b, h, q, ln, h1, h2), lo, hi, gg, ph = s
    L.append('search %d %d %d %d %d %d %d %d %d %d %d' % (t, b, h, q, ln, h1, h2, lo, hi, gg, ph))
else:
    L.append('search -')
open(os.path.join(dst, 'state.txt'), 'w').write('\n'.join(L) + '\n')
for f in ('events.txt', 'cuts.txt'):
    shutil.copy(os.path.join(src, f), os.path.join(dst, f))
ev = [tuple(x) for x in st['events']]
fe = [tuple(map(int, l.split())) for l in open(os.path.join(src, 'events.txt')) if l.strip()]
assert ev == fe, 'events.txt differs from state.pkl'
print('exported t=%d events=%d' % (st['t'], len(ev)))
