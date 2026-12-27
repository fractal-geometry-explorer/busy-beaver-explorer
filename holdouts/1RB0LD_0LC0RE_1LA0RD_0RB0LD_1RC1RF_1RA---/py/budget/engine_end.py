"""What the engine end adds to the chain between two overflows (README "The engine end").

    PREOV=.../preov_5.4e279.txt python3 py/budget/engine_end.py

py/budget/events.py logs each chain from the engine start of py/transient/refill.py, where the head of the
final carry is often still well short of the engine. Here only the overflows are used where that head stands on
the engine cell of py/transient/results/engpos_5.4e279.txt, so the chain is whole. For each pair of consecutive
such overflows, the chain that casc + fill to capacity + re-read gives (levels.machine_next) is compared with
the real next chain, read from the far end.
"""
import os, sys, io, contextlib, collections
here = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = ['levels.py', 'random', '1', '0']
with contextlib.redirect_stdout(io.StringIO()):
    exec(open(os.path.join(here, 'levels.py')).read().replace('os.path.dirname(os.path.abspath(__file__))', repr(here)))
sys.argv = argv
eng = {}
for line in open(os.path.join(here, '..', 'transient', 'results', 'engpos_5.4e279.txt')):
    f = line.split()
    if len(f) == 2 and f[0].isdigit(): eng[int(f[0])] = int(f[1])

whole = {}; starts = 0
for li in range(1, max(eng) + 2):
    try: t0 = find_start(li)
    except Exception: t0 = None
    if t0 is None: continue
    starts += 1
    tape, p, s, lo, hi = load(li)
    for _ in range(t0): p, s = step(tape, p, s)
    e = eng.get(li - 1)
    if e is None or p != e: continue
    ch = chain(''.join(str(tape.get(i, 0)) for i in range(lo, e - 1)))
    if ch: whole[li] = (ch[1], ''.join('T' if x[0] == 't1' else '1' if x[1] else '0' for x in reversed(ch[0])))

pairs = [li for li in sorted(whole) if li + 1 in whole]
print('overflows with an engine start: %d; chain whole (head on the engine cell): %d; consecutive pairs: %d'
      % (starts, len(whole), len(pairs)))
print('\n  i  kind  predicted beyond the common part | real beyond the common part')
res = collections.Counter(); rows = collections.Counter(); blocks = 0
for li in pairs:
    k, w = whole[li]; k2, w2 = whole[li + 1]
    kind, lv2 = machine_next(k, w); pk, pw = word(lv2)
    P = '1' * pk + pw; R = '1' * k2 + w2; n = 0
    while n < min(len(P), len(R)) and P[n] == R[n]: n += 1
    pt, rt = P[n:], R[n:]
    if not pt: key = 'prediction is the whole far part, the engine adds rows'
    elif set(pt) == {'1'} and rt[0] == '0': key = 'the last digits of the prediction are ones, the real chain has a 0 there'
    else: key = 'differs deeper'
    res[(kind[:3], key)] += 1; rows[len(R) - len(P)] += 1; blocks += R.count('T') - P.count('T')
    print('%3d  %-4s  %s | %s' % (li, kind, pt or '-', rt or '-'))
print()
for key, v in sorted(res.items(), key=lambda x: -x[1]): print('%4d  %s / %s' % (v, key[0], key[1]))
print('rows the real chain has more than the prediction:', dict(sorted(rows.items())))
print('blocks more than the prediction, summed over the pairs:', blocks)
