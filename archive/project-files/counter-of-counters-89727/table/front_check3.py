"""Token-level front check: every 2-group window of counter tokens against every suffix of the exact old-tape
language 00101 (W8 X)* 010010 (01)^e _ ; runs group_macro.local (RA end transition, state C=2) and records halts,
outputs with 11 / 0000, and cases that need more of Y."""
import sys, itertools, collections, signal
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Ctx, Blank, Halted, TouchContext, NeedSplit
W8 = '01001001'; XS = ['', '01', '0101', '010101', '010010', '01010010']
words = set()
for nb in range(0, 4):
    for xs in itertools.product(XS, repeat=nb):
        for e in range(0, 3):
            words.add('00101' + ''.join(W8 + x for x in xs) + '010010' + '01' * e)
suffixes = set()
for w in words:
    for i in range(len(w)): suffixes.add(w[i:])
suffixes = sorted(suffixes, key=len)
TOK = [(2, 5), (2, 1), (3, 4), (4, 3), (2, 3), (3, 5), (2, 2), (2, 4), (3, 3), (2, 6)] + ([(1, 1), (1, 2), (1, 3), (1, 4)] if 'P1' in sys.argv else [])
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
res = collections.Counter(); bad = []; H = collections.Counter(); EX = []; HW = collections.Counter()
def h(*a): raise TimeoutError()
signal.signal(signal.SIGALRM, h)
n = 0
for win in itertools.product(TOK, repeat=2):
    for y in suffixes:
        n += 1
        if n > LIM: break
        Y = [int(c) for c in y] + [Blank()]
        reading = G.gcells(list(reversed(list(win)))) + [0, 1, 0]
        signal.alarm(5)
        try:
            ng, Y2, st = G.local(reading, 2, Y, ctxleft=True)
            ys = G.ystr(Y2).replace('_', '')
            if '11' in ys or '0000' in ys: res['bad-Y'] += 1; bad.append(('badY', win, y, ys))
            else:
                res['ok'] += 1
                yy = G.ystr(Y2); yo = y + '_'; i = 0
                while i < min(len(yy), len(yo)) and yy[-1 - i] == yo[-1 - i]: i += 1
                H[(yy[:len(yy) - i], len(yo) - i)] += 1; HW[yy[:len(yy) - i]] += 1
                if len(yy) - i > 5 and len(EX) < 12: EX.append((win, y, yy, ng))
        except Halted: res['HALT'] += 1; bad.append(('HALT', win, y))
        except TouchContext as e: res['touch' + str(e)] += 1
        except TimeoutError: res['timeout'] += 1
        except Exception as e: res[type(e).__name__] += 1
        finally: signal.alarm(0)
print('cases', n, dict(res))
for b in bad[:30]: print(b)
print('distinct front words h', len(HW))
for w, c in HW.most_common(40): print('  h', repr(w), c)
for e in EX: print('EX', e)
