"""Closure of the RA end transition at token level: start from full first-layer old tapes
00101 (W8 X)^nb 010010 (01)^e _ , apply group_macro.local with every 2-group window of counter tokens, and follow
the resulting Y (BFS). Reports halts, Y with 11/0000, and the set of front words h (Y2 = h + suffix of Y)."""
import sys, itertools, collections, signal
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted, TouchContext
W8 = '01001001'; XS = ['', '01', '0101', '010101', '010010', '01010010']
NB = int(sys.argv[1]); EEND = 'EEND' in sys.argv
TOK = [(2, 5), (2, 1), (3, 4), (4, 3), (2, 3), (3, 5), (2, 2), (2, 4), (3, 3), (2, 6)]
starts = set()
for nb in range(0, NB + 1):
    for xs in itertools.product(XS, repeat=nb):
        for e in range(0, 3): starts.add('00101' + ''.join(W8 + x for x in xs) + '010010' + '01' * e)
seen = set(starts); todo = list(starts); res = collections.Counter(); HW = collections.Counter(); bad = []
def h(*a): raise TimeoutError()
signal.signal(signal.SIGALRM, h)
memo = {}
while todo:
    y = todo.pop()
    moves = [('RA', win, None) for win in itertools.product(TOK, repeat=2)]
    if EEND: moves += [('EE', win, P) for P in (3, 4, 5, 6, 7) for win in list(itertools.product(TOK, repeat=2)) + [()]]
    for kind, win, P in moves:
        Y = [int(c) for c in y] + [Blank()]
        signal.alarm(5)
        try:
            if kind == 'RA':
                reading = G.gcells(list(reversed(list(win)))) + [0, 1, 0]
                ng, Y2, st = G.local(reading, 2, Y, ctxleft=True)
            else:
                reading = G.gcells(list(reversed(list(win)))) + [0, 1] * P + [1, 1, 1]
                ng, Y2, st = G.local(reading, 4, Y, ctxleft=bool(win))
        except Halted: res['HALT'] += 1; bad.append(('HALT', kind, win, P, y)); continue
        except Exception as e: res[type(e).__name__] += 1; continue
        finally: signal.alarm(0)
        yy = G.ystr(Y2)
        ys = yy.replace('_', '')
        if '11' in ys or '0000' in ys: res['badY'] += 1; bad.append(('badY', kind, win, P, y, yy)); continue
        res['ok'] += 1
        yo = y + '_'; i = 0
        while i < min(len(yy), len(yo)) and yy[-1 - i] == yo[-1 - i]: i += 1
        HW[yy[:len(yy) - i]] += 1
        y2 = yy.rstrip('_').rstrip('0') if yy.endswith('_') else yy
        if y2 not in seen: seen.add(y2); todo.append(y2)
print('NB', NB, 'Y states', len(seen), dict(res))
print('front words h:', dict(HW.most_common(30)), 'distinct', len(HW))
for b in bad[:20]: print(b)
