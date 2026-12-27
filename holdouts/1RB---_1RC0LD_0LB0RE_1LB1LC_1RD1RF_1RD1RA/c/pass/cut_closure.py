#!/usr/bin/env python3
"""cut_closure: one pass of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA, cut into short pieces that start from free counts.

sympass.py follows a whole pass and keeps every relation between the run lengths. After a merge the inner loops repeat with a
count that depends on all earlier ones, and the cases do not end. Here a path is cut after its second inner loop, as soon as a
counted block on the left side (at the start: on the right side) is used up, and with -s N also after N steps and jumps. The
configuration at the cut is turned into a shape: state, left side and right side as cells and blocks w^k+ ("k or more copies
of w"), where the relations between the counts are forgotten, counts below 4 (option -e) stay exact and nine or more 1s in
a row become 1^4+. Every new shape is run the same way with free counts.
If the list of shapes ends and no piece shows a halt or an unsafe birth, then no pass from the start pattern contains one: a
pass is a chain of such pieces. Forgetting relations can only add behaviour, so a danger found here need not be real.

usage: cut_closure.py "PATTERN" [CONDITION...] [-t SECONDS] [-s N] [-e N] [-f N] [-c FILE] [-n SAMPLES] [-l]
  the pattern and the conditions are those of sympass.py, without R; -t stops after so many seconds (default 1200); counts
  below -e stay exact (default 4), with -f N only below N for 101, 110, 011 farther from the head; -c keeps the finished pieces
  in a file and goes on from it; -l prints the shapes; -n tests the closed list with a plain simulator that shares no code with sympass: SAMPLES random members of
  every shape must all reach the end of the pass, with no halt or unsafe birth on the way.
needs pip install z3-solver; uses all cores"""
import argparse, collections, multiprocessing as mp, os, pickle, random, sys, time
import z3
import sympass as S

CAP, FAR, ONES, LOOPS, STEPS = 4, 0, 9, 2, 10 ** 9
STATES = 'ABCDEF'

# ----- shapes: tuples, nearest first, of cells '0', '1' and blocks (word, least count)
def merge(seq, far=0):
    """normal form: blocks are rotated towards the head and take up the copies next to them; long exact runs become blocks"""
    seq = list(seq); cell = lambda c: isinstance(c, str); cap = lambda w: far if far and len(w) == 3 else CAP
    def once():
        for i, b in enumerate(seq):
            if not cell(b):
                w, e = b; L = len(w)
                if i and not cell(seq[i - 1]) and seq[i - 1][0] == w: seq[i - 1:i + 1] = [(w, min(cap(w), seq[i - 1][1] + e))]; return True
                if i and seq[i - 1] == w[-1]: seq[i - 1:i + 1] = [(w[-1] + w[:-1], e), w[-1]]; return True      # x (..x)^e = (x..)^e x
                if tuple(seq[i + 1:i + 1 + L]) == tuple(w): seq[i:i + 1 + L] = [(w, min(cap(w), e + 1))]; return True
                if i >= L and tuple(seq[i - L:i]) == tuple(w): seq[i - L:i + 1] = [(w, min(cap(w), e + 1))]; return True
                continue
            for L in (1, 2, 3):
                w = seq[i:i + L]; k = 1
                if len(w) < L or not all(map(cell, w)) or L > 1 and len(set(w)) == 1: continue
                while seq[i + k * L:i + k * L + L] == w: k += 1
                if k >= (ONES if L == 1 else cap(w)): seq[i:i + k * L] = [(''.join(w), cap(w))]; return True
        return False
    while once(): pass
    return tuple(seq)
def far(sh):
    """option -f: behind the first two blocks or repeats next to the head, FAR or more copies of a word of three cells become a block"""
    if not FAR: return sh
    i = n = 0
    while i < len(sh) and n < 2:
        if not isinstance(sh[i], str): i += 1; n += 1; continue
        best = 1
        for L in (1, 2, 3):
            w = sh[i:i + L]; k = 1
            if len(w) < L or not all(isinstance(c, str) for c in w) or L > 1 and len(set(w)) == 1 or w == ('0',): continue
            while sh[i + k * L:i + k * L + L] == w: k += 1
            if k >= (3 if L == 1 else 2): best = max(best, k * L)
        i += best; n += best > 1
    return sh[:i] + merge([(c[0], min(c[1], FAR)) if len(c[0]) == 3 else c for c in sh[i:]], FAR)
def shape(side, cons):
    """a side of a sympass configuration (farthest block first) as a shape: least possible count of each block, up to CAP"""
    p = S.Path(0, [], [], cons); out = []
    for w, e in reversed(side):
        if S.isint(e): out += w * e; continue
        lb = 0
        while lb < CAP and not p.sat(e == lb): lb += 1
        if p.sat(e > lb): out.append((w, lb))
        else: out += w * lb
    return far(merge(out))
def blocks(sh, cons, tag):
    out = []
    for i, c in enumerate(sh):
        if isinstance(c, str): out.append((c, 1)); continue
        v = z3.Int(tag + str(i)); cons.append(v >= c[1]); out.append((c[0], v))
    return out
def covers(a, b):
    f = lambda s, t: len(s) == len(t) and all(x == y or len(x) == len(y) == 2 and x[0] == y[0] and x[1] <= y[1] for x, y in zip(s, t))
    return a[0] == b[0] and f(a[1], b[1]) and f(a[2], b[2])
def words(k): return tuple(tuple(c if isinstance(c, str) else (c[0],) for c in s) for s in k)
def text(k):
    if k[0] == 'start': return ' '.join((k[1],) + k[2])
    g = lambda s, d: ' '.join([c if isinstance(c, str) else '(%s)^%d+' % (c[0][::d], c[1]) for c in s][::d])
    return '%s  %s | %s' % (k[0], g(k[1], -1), g(k[2], 1))

# ----- one piece
def piece(key):
    cons = []; left = []; state = None
    if key[0] == 'start':
        right, vs = S.parse(key[1]); cons = [v >= 0 for v in vs.values()] + [eval(c, {}, vs) for c in key[2]]
    else: state = STATES.index(key[0]); left = blocks(key[1], cons, 'l')[::-1]; right = blocks(key[2], cons, 'r')
    counted = lambda side: sum(not S.isint(e) for w, e in side)
    side = 'right' if key[0] == 'start' else 'left'; n0 = counted(right if key[0] == 'start' else left); plain = S.Path.step
    def step(p):
        if not p.assume and p.nsteps > 1 and (p.nsteps > STEPS or counted(getattr(p, side)) < n0 or
                p.log and p.log[-1].startswith('loop') and sum(l.startswith('loop') for l in p.log) >= LOOPS): raise S.Open('cut')
        return plain(p)
    S.Path.step = step
    try: outs = S.run(right, cons, state=state, left=left)
    finally: S.Path.step = plain
    return key, {('CUT', (STATES[i[0]], shape(i[1], c), shape(i[2], c))) if k == 'OPEN' else (k, None) for k, c, i, l in outs}

def save(cache, name, note):
    with open(name + '.tmp', 'wb') as f: pickle.dump(cache, f)
    os.replace(name + '.tmp', name)
    if 'LR_CKPT' in os.environ:                        # progress line for tools/longrun
        open(os.path.join(os.environ['LR_CKPT'], '.p'), 'w').write(note); os.replace(os.path.join(os.environ['LR_CKPT'], '.p'), os.path.join(os.environ['LR_CKPT'], 'PROGRESS'))
def close(start, limit, name=None):
    cache = pickle.load(open(name, 'rb')) if name and os.path.exists(name) else {}; saved = time.time()
    class Known:                                       # a piece whose result was saved earlier
        def __init__(s, k): s.k = k
        def ready(s): return True
        def get(s): return s.k, cache[s.k]
    seen = {start: None}; like = {}; todo = [start]; pend = []; bad = []; done = 0; t0 = last = time.time()
    with mp.Pool() as pool:
        while (todo or pend) and time.time() - t0 < limit:
            todo.sort(key=lambda k: k[0] != 'start' and sum(c[1] for s in k[1:] for c in s if not isinstance(c, str)))
            while todo and len(pend) <= mp.cpu_count(): k = todo.pop(0); pend.append(Known(k) if k in cache else pool.apply_async(piece, (k,)))
            for f in [f for f in pend if f.ready()]:
                pend.remove(f); key, res = f.get(); done += 1; cache[key] = res
                for kind, k in sorted(res, key=str):
                    if kind == 'CUT':
                        near = like.setdefault(words(k), [])       # the shapes that differ from k in least counts only
                        if any(covers(o, k) for o in near): continue
                        todo = [o for o in todo if not (o in near and covers(k, o))]      # a shape inside a wider one need not be run
                        near.append(k); seen[k] = key; todo.append(k)
                    elif kind != 'NEXT': bad.append((kind, key))
            if time.time() - last > 60: last = time.time(); print('%4.0f s: %d pieces done, %d waiting, %d problems' % (last - t0, done, len(todo) + len(pend), len(bad)), file=sys.stderr, flush=True)
            if name and time.time() - saved > 180: save(cache, name, '%d pieces done, %d waiting, %d problems' % (done, len(todo) + len(pend), len(bad))); saved = time.time()
            if not any(isinstance(f, Known) for f in pend): time.sleep(0.003)
        pool.terminate()
    if name: save(cache, name, '%d pieces done, %d waiting, %d problems' % (done, len(todo) + len(pend), len(bad)))
    return seen, bad, done, len(todo) + len(pend), time.time() - t0

# ----- the test: a plain simulator on random members
TABLE = {s + str(c): t for s, r in zip(STATES, ('1RB --- ', '1RC 0LD', '0LB 0RE', '1LB 1LC', '1RD 1RF', '1RD 1RA')) for c, t in enumerate(r.split())}
def sample(a):
    """run one random member of a shape; returns None if it ends as it must, else what went wrong"""
    k, seed = a; rnd = random.Random(seed); f = lambda s: ''.join(c if isinstance(c, str) else c[0] * (c[1] + rnd.choice((0, 1, 2, 3, 5, 8, 13))) for c in s)
    if k[0] == 'start':
        while True:
            vs = {t.split(':')[1]: rnd.randrange(24) for t in k[1].split() if ':' in t and not t.split(':')[1].isdigit()}
            if all(eval(c.replace('/', '//'), {}, vs) for c in k[2]): break
        q = 'B'; L = []; R = [c for t in k[1].split() for c in {'a': '10', 'b': '110'}.get(t[0], t[0]) * int(vs.get(t[2:], t[2:] or 1))][::-1] + ['0']
    else: q = k[0]; L = list(f(k[1]))[::-1]; R = list(f(k[2]))[::-1]
    for n in range(10 ** 7):
        l = ''.join(L[-10:])[::-1]
        if (n or k[0] != 'start') and q == 'B' and (not R or R[-1] == '0') and '1' not in L: return None
        c = R.pop() if R else '0'
        if q == 'D' and c == '0' and R[-2:] == ['1', '1'] and not (l.startswith('110101001') and '1' not in L[:-9]): return 'BIRTH', text(k), seed
        t = TABLE[q + c]
        if t == '---': return 'HALT', text(k), seed
        if t[1] == 'R': L.append(t[0])
        else: R.append(t[0]); R.append(L.pop() if L else '0')
        q = t[2]
    return 'NO END', text(k), seed

if __name__ == '__main__':
    ap = argparse.ArgumentParser(usage=__doc__[__doc__.index('usage:') + 7:]); ap.add_argument('pattern'); ap.add_argument('cond', nargs='*')
    ap.add_argument('-t', type=float, default=1200); ap.add_argument('-c'); ap.add_argument('-l', action='store_true'); ap.add_argument('-n', type=int, default=0)
    ap.add_argument('-e', type=int, default=CAP); ap.add_argument('-f', type=int, default=FAR); ap.add_argument('-s', type=int, default=STEPS)
    a = ap.parse_args(); STEPS = a.s; CAP = a.e; FAR = a.f
    mp.set_start_method('fork')                            # the workers need the options
    seen, bad, done, waiting, t = close(('start', a.pattern, tuple(a.cond)), a.t, a.c)
    print('%s: %d shapes, %d pieces run, %d waiting, %d problems, %.0f s' % ('CLOSED' if not waiting and not bad else 'NOT CLOSED', len(seen), done, waiting, len(bad), t))
    for kind, k in bad[:5]:
        print(kind)
        while k: print('    ' + text(k)); k = seen[k]
    if a.l: print('\n'.join(map(text, seen)))
    if a.n and not waiting:
        with mp.Pool() as pool: res = pool.map(sample, [(k, i) for k in seen for i in range(a.n if k[0] != 'start' else 100 * a.n)], chunksize=20)
        wrong = [r for r in res if r]
        print('%d random members simulated, %d wrong' % (len(res), len(wrong)), *wrong[:5], sep='\n')
