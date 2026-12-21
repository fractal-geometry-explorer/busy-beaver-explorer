import sys, time, mctl
D='1(11)*00'; S='1(01)(01)*'; DEF='(10)*1*01101'; PL='10101010(10)*(11)*101101'
X=f'({S}|{DEF}|{PL})'
BASE='((10)(10)*((11)(11)*|(111)(111)*(1|11|)|1(11)*|)|0|1|1(11)(11)*|)'
LRX = sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] else f'{X}*{BASE}'
RRX = sys.argv[2] if len(sys.argv) > 2 and sys.argv[2] else f'(1|10|10 0|)({D}((10)(10)*|1|))*'
t=time.time()
ch = mctl.Checker(LRX, RRX, V=int(sys.argv[3]) if len(sys.argv)>3 else 12)
print('DFA', ch.L.n, ch.R.n, 'prep %.1fs' % (time.time()-t))
par, halts, unc, res = ch.run(maxn=300000)
print(res, len(par), 'uncovered', len(unc), '%.1fs' % (time.time()-t))
from dctl import sample_words
swL, swR = sample_words(ch.L.D, 60), sample_words(ch.R.D, 60)
def show(c):
    if c[0]=='M': return f"M {c[1]}  L={swL.get(c[2],'?')!r:30} R={swR.get(c[3],'?')!r}"
    return f"W {c[1]}  L={swL.get(c[2],'?')!r:30} R={swR.get(c[3],'?')!r} {'fresh' if c[4] else ''}"
for (c, why) in unc[:8]: print('UNC', show(c), why)
if halts:
    p = mctl.path(par, halts[0][0])
    for (c, how) in p[-40:]: print(f'{how:18}', show(c))
