import sys, time
from sba import *
from learn import load
tm, fn, only, seedi, L, J, j = sys.argv[1:8]
mir = len(sys.argv) > 8 and sys.argv[8] == 'm'
T = parse_tm(tm, mir); sm = load(fn, 0)
st, g, d = only.split(','); typ = (ord(st) - 65, int(g), int(d)); lists = sm[typ]
seed = lists[int(seedi)]
A, status = attempt(T, typ, seed, int(L), int(J), int(j), maxnt=30000, fuel=100000, maxword=1500, maxshapes=3000)
print(status, '%.1fs' % A.time, 'nonterminals', len(A.prods), 'contracts', len(A.C), 'shapes', sum(len(x) for x in A.C.values()), 'evals', A.nevals, 'steps', A.nsteps)
if status != 'CLOSED': print(str(getattr(A, 'fail', ''))[:500])
else:
    test = lists[int(seedi)::3]
    print('real tapes accepted', sum(A.accepts(x) for x in test), 'of', len(test))
