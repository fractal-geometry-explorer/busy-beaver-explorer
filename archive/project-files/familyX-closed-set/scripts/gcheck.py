import sys, pickle, re, time, itertools
sys.path.insert(0,'.')
from rlang import RLang
from fix import run
from zparse import zparse
import vxrec as vx
E0=int(sys.argv[1]); maxw=int(sys.argv[2]); ncl=int(sys.argv[3])
fronts=pickle.load(open(sys.argv[4] if len(sys.argv)>4 else 'ufronts_7_9.pkl','rb'))[0]
x=vx.VX(vx.M1); x.start()
while x.round_no<4*E0: x.round()
top=x.word()
T='(D|o|i)'
loose=[''.join(p) for n in range(1,maxw+1) for p in itertools.product('01',repeat=n)]
W='('+'|'.join('<%s>'%w for w in loose)+')'
G=T+'*'
for _ in range(ncl): G=T+'*('+W+G+')?'
BODY='(<>|<0>|<00>|<10>|<110>|<010>)'+G
FR='('+'|'.join('(<00110>)*<%s>'%f for f in sorted(fronts))+')'
rx='(%s%s|%s)'%(FR,BODY,BODY)
L=RLang(rx); t=time.time()
assert L.member(top)
res=run(L,top)
print(res[0],'%.1fs'%(time.time()-t), res[1:4] if res[0]=='CLOSED' else '')
def W_(q): return L.wit.get(q, L.rep.get(q,'?')) or '?'
if res[0]=='BAD': print('window',res[1],'arg witness',''.join(zparse(res[3])[1]), res[3][:80])
if res[0]=='EMPTY': print(res[2][:100], ''.join(zparse(res[2])[1]) if res[2]!='?' else '')
def show(q,d=0,maxd=8):
    if d>maxd: return
    y=L.why.get(q)
    print('  '*d+(y[0] if y else 'None'),'|',''.join(zparse(W_(q))[1])[:90] if W_(q)!='?' else '?')
    if y:
        for z in y[1:]:
            if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): show(z,d+1,maxd)
if res[0]=='BAD': show(res[2])
