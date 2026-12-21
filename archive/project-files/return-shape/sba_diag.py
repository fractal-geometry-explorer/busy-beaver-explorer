import sys, collections
from sba import *
from learn import load
tm, fn, only, seedi, L, J, j = sys.argv[1:8]
mir = len(sys.argv) > 8 and sys.argv[8] == 'm'
maxnt = int(sys.argv[9]) if len(sys.argv) > 9 else 8000
T = parse_tm(tm, mir); sm = load(fn, 0)
st, g, d = only.split(','); typ = (ord(st) - 65, int(g), int(d)); lists = sm[typ]
A, status = attempt(T, typ, lists[int(seedi)], int(L), int(J), int(j), maxnt=maxnt, fuel=100000, maxword=1500, maxshapes=3000)
print(status, '%.1fs' % A.time, 'nonterminals', len(A.prods), 'contracts', len(A.C), str(getattr(A, 'fail', ''))[:300])
c = collections.Counter((chr(65 + k[0]), fmt_cells(k[1])) for k in A.C)
print('distinct (state,ctx):', len(c)); print(c.most_common(40))
h = collections.Counter(fmt_cells(N[5]) for N in A.prods if isinstance(N, tuple) and N[0] == 'O')
print('heads:', h.most_common(30))
tk = collections.Counter(t for N, ps in A.prods.items() for (t, _) in ps); print('tokens:', sorted(tk.items()))
