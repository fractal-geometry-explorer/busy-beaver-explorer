"""(chain fill, epoch) events for budgetlp (README "A budget for the long P2s"; computed, not proved).

    PREOV=preov_5.4e279.txt python3 py/budget/events.py FIRST LAST > part.txt      (about 2 minutes for all 471 on 4 cores)

One line per overflow ("epoch") of the tape list of py/preov.py, from the engine start that py/transient/refill.py
uses (head in C on the engine cell B, chain to the left end, right counter to its end):

    E i k t n kind m word        the chain at the overflow, read from the far end: top run of k digits 1, then
                                 `word` over 0/1 (digits 1000/1010) and T (blocks 110), n rows with t blocks;
                                 kind and m are what casc (lean/Ovf.lean) says: m normal calls, then brkD/brkF/brkC/abs
    P i k word                   the chain casc + refill + re-read predict for the next overflow (top run, rows behind)
    F i back settle front top    steps from the overflow (head first left of the old left end) until the head is
                                 back on B, and until the transient has settled (c/transient.c); calls into the
                                 chain front (leftward steps over cell B - 2) and into the top run (leftward steps
                                 into its nearest cell) from the overflow until the settle time
    L i time rel front top time2 front2 top2
                                 a long P2 window: steps after the overflow, cell relative to B, the two call counts
                                 at the window, and the same three numbers when the head is back on the window cell
                                 in C (the +3 of the long P2 is done)
"""
import os, sys, re
here = os.path.dirname(os.path.abspath(__file__))
tr_dir = os.path.join(here, '..', 'transient')
sys.path.insert(0, tr_dir); sys.path.insert(0, os.path.join(here, '..'))
first, last = int(sys.argv[1]), int(sys.argv[2])
sys.argv = [sys.argv[0], '0', '0']
exec(open(os.path.join(tr_dir, 'refill.py')).read().split('res=collections.Counter()')[0])
from toprun import toprun

lset = {}
for line in open(os.path.join(tr_dir, 'results', 'transient_5.4e279.txt')):
    f = line.split()
    if f and f[0].isdigit():
        lset[int(f[0])] = int(dict(re.findall(r'(\w+)=([+-]?\d+)', line))['lset'])
lines = open(os.environ['PREOV']).read().split('\n')

for li in range(first, last):
    f = lines[li].split() if li < len(lines) else []
    if len(f) < 7: continue
    k0, off, word = toprun(f[6])
    if word not in ('1010', '0101'): continue          # the job's last tape, taken after its last overflow
    t0 = find_start(li)
    if t0 is None:
        print('# %d no engine start' % li); continue
    tape, p, s, lo, hi = load(li)
    for _ in range(t0): p, s = step(tape, p, s)
    B = p
    pre = ''.join(str(tape.get(i, 0)) for i in range(lo, p - 1))
    ch = chain(pre)
    if ch:
        rs, k = ch
        w = ''.join('T' if x[0] == 't1' else '1' if x[1] else '0' for x in reversed(rs))
        r = C.casc(rs, k)
        kind = 'none' if r is None else r[1][0] + (r[1][1] if r[1][0] == 'brk' else '')
        print('E', li, k, w.count('T'), len(w), kind, '-' if r is None else r[0], w or '-')
        if r:
            rows = C.rows_of(r[1]); pw, rest, cells = rr(C.pabsorb(rows, cap(rows)))
            pw = ''.join(pw); k2 = len(pw) - len(pw.lstrip('1'))
            print('P', li, k2, pw[k2:] or '-', 'left', len(rest))
    X = lo + off + 4 * k0                                # nearest cell of the top run is X - 1
    t = 0; ov = None; back = None; front = top = 0; pend = None; fdone = False
    lim = lset.get(li, 0) + 60000
    while t < lim:
        c = tape.get(p, 0)
        if ov is not None and s == 'C' and c == 0 and tape.get(p + 1, 0) and tape.get(p + 2, 0) and tape.get(p - 1, 0) \
                and not tape.get(p - 2, 0) and tape.get(p - 3, 0):
            pend = (t - ov, p, front, top)
        q, s = step(tape, p, s); t += 1
        if ov is not None:
            if p == X and q == X - 1: top += 1
            if p == B - 2 and q == B - 3: front += 1
        p = q
        if ov is None and p < lo: ov = t
        if ov is not None and back is None and p == B: back = t - ov
        if pend and p == pend[1] and s == 'C' and t - ov > pend[0] + 1:
            print('L', li, pend[0], pend[1] - B, pend[2], pend[3], t - ov, front, top); pend = None
        if ov is not None and not fdone and t - ov >= lset.get(li, 0):
            print('F', li, -1 if back is None else back, lset.get(li, 0), front, top); fdone = True
    sys.stdout.flush()
