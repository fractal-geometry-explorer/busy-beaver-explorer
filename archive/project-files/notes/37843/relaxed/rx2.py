import random, sys, copy, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import Sim, show, SEP, cells
from scan import segs
def badk(t):
    g = segs(t); out=set()
    for i, x in enumerate(g):
        if type(x) is str and x in ('"110"', '"1110"') and i + 1 < len(g) and g[i + 1] == '|': out.add(x)
        if x=='|' and i+1<len(g) and g[i+1]=='|': out.add('||')
    return out
R0 = int(sys.argv[1]); base = Sim(); base.run(max_rounds=R0)
print('start', show(base.toks)[:200])
C = collections.Counter(); ex = {}
for seed in range(int(sys.argv[2])):
    rng = random.Random(seed); s = copy.deepcopy(base); p = float(sys.argv[4]); hist=[]
    while not s.halted and s.rounds < R0 + int(sys.argv[3]) and len(s.toks) < 3000:
        t = s.toks
        if t and type(t[0]) is list and len(t) > 1 and t[1:5] == SEP and rng.random() < p: t.pop(0)
        hist.append(show(s.toks)[:160])
        for k in badk(s.toks):
            C[k] += 1
            if k not in ex: ex[k] = hist[-12:]
        if not s.jump_if(): s.explicit()
    if s.halted: C['HALT'] += 1; ex['HALT']=hist[-12:]
print(dict(C))
for k, h in ex.items(): print(k); print('\n'.join('   '+x for x in h))
