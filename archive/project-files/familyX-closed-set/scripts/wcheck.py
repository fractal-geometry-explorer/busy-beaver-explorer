import sys, pickle, re, time
sys.path.insert(0,'.')
from rlang import RLang, SufLang
from fix import run
from zparse import zparse
import vxrec as vx
fronts=pickle.load(open(sys.argv[4] if len(sys.argv)>4 else 'ufronts_7_9.pkl','rb'))[0]
E0=int(sys.argv[1]); wfile=sys.argv[2]
x=vx.VX(vx.M1); x.start()
while x.round_no<4*E0: x.round()
top=x.word()
def build(widgets):
    T='(D|o|i)'
    mid=[w for w in widgets if not w.endswith('$') and not w.startswith('^')]
    end=[w[:-1] for w in widgets if w.endswith('$') and not w.startswith('^')]
    st=[w[1:] for w in widgets if w.startswith('^') and not w.endswith('$')]
    full=[w[1:-1] for w in widgets if w.startswith('^') and w.endswith('$')]
    alts=[T+'*']
    if mid: alts.append(T+'*('+'|'.join(mid)+')'+T+'*')
    if end: alts.append(T+'*('+'|'.join(end)+')')
    salts=list(alts)
    if st: salts.append('('+'|'.join(st)+')'+T+'*')
    if full: salts.append('('+'|'.join(full)+')')
    BODY='((<0>|<>)(o|i)('+'|'.join(alts)+')|<00>('+'|'.join(salts)+'))'
    FR='('+'|'.join('(<00110>)*<%s>'%f for f in sorted(fronts))+')'
    ARG='(<>|<0>|<00>)('+'|'.join(salts)+')'
    return ('%s%s'%(FR,BODY), ARG)
class SL(RLang):
    pass
widgets=open(wfile).read().split()
for it in range(int(sys.argv[3])):
    L=SufLang(*build(widgets)); t=time.time()
    assert L.member(top)
    res=run(L,top)
    print(it,res[0],'%.1fs'%(time.time()-t), res[1:4] if res[0]!='EMPTY' else res[2][:150], flush=True)
    if res[0]!='EMPTY': break
    w=res[2]; print('   parse',''.join(zparse(w)[1]),flush=True); break
def W(q): return L.wit.get(q, L.rep.get(q,'?'))
def show(q,d=0,maxd=5):
    if d>maxd: return
    y=L.why.get(q)
    print('  '*d+(y[0] if y else 'None'),'|',''.join(zparse(W(q))[1])[:90])
    if y:
        for z in y[1:]:
            if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): show(z,d+1,maxd)
y=res[1]
print(y if not isinstance(y,tuple) else y[0])
if isinstance(y,tuple):
    for z in y[1:]:
        if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): show(z)
if len(sys.argv)>5:
    from realstates import collect
    t0=time.time()
    real=collect(L,7,8,int(sys.argv[5]))
    print('real states',len(real),'%.0fs'%(time.time()-t0))
    nonreal=[q for q in L.A if q not in real]
    print('A',len(L.A) if hasattr(L,'A') else None,'nonreal in A',len(nonreal))
    # walk derivation of the junk state and print realness
    def walk(q,d=0):
        if d>12: return
        y=L.why.get(q)
        print('  '*d+('REAL ' if q in real else 'fake ')+(y[0] if y else 'None'),'|',''.join(zparse(W(q))[1])[:90], '| real rep:', ''.join(zparse(real[q])[1])[:60] if q in real else '')
        if y:
            for z in y[1:]:
                if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): walk(z,d+1)
    for z in res[1][1:]:
        if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): walk(z)
