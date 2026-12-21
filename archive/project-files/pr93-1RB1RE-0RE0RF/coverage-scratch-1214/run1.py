import sys; from dctl import *
W = '1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB0LF'
lrx, rrx = sys.argv[1], sys.argv[2]
L, Rd = SideDFA(lrx), SideDFA(rrx)
print('DFA sizes', L.n, Rd.n)
par, bad, res = bfs(W, 'C', L, Rd, halt_test=w_halt, maxn=int(3e6))
print(res, len(par))
if bad:
    sl, sr = sample_words(L), sample_words(Rd)
    tr = trace(par, bad[0][0])
    for x in tr[-30:]:
        q, a, b = x
        print('  %s  %30s  %s> %s' % (q, sl.get(a, '?')[::-1], q, sr.get(b, '?')), 'SINK' if a == L.sink or b == Rd.sink else '')
