import sys, pickle, re, time
sys.path.insert(0,'.')
from rlang import RLang
from fix import run
from zparse import zparse
import vxrec as vx
fronts,bshape,argshape=pickle.load(open(sys.argv[1],'rb'))
extra=[]  # extra body shapes added by refinement
if len(sys.argv)>3: extra=open(sys.argv[3]).read().split()
E0=int(sys.argv[2])
x=vx.VX(vx.M1); x.start()
while x.round_no<4*E0: x.round()
top=x.word()
def s2rx(sh):
    out=''; j=0
    while j<len(sh):
        c=sh[j]
        if c=='<': k=sh.index('>',j); out+=sh[j:k+1]; j=k+1
        elif c=='B': out+='(D|o|i)*'; j+=1
        else: out+=c; j+=1
    return out if out else '<>'
def build(bs, as_):
    BODY='('+'|'.join(s2rx(s) for s in sorted(bs))+')'
    ARG='('+'|'.join(s2rx(s) for s in sorted(as_))+')'
    FR='('+'|'.join('<%s>'%f for f in sorted(fronts))+')'
    return '(<00110>)*(%s%s|%s)'%(FR,BODY,ARG)
bs=set(bshape)|set(extra); as_=set(argshape)|set(extra)
for it in range(int(sys.argv[4]) if len(sys.argv)>4 else 1):
    rx=build(bs,as_); t=time.time()
    L=RLang(rx)
    print('top in L:',L.member(top), 'states...', flush=True)
    res=run(L,top)
    print(it,res[0],'%.1fs'%(time.time()-t), res[1:4] if res[0]!='EMPTY' else res[2][:150], flush=True)
    if res[0]!='EMPTY': break
    w=res[2]; sh=re.sub(r'([Doi])[Doi]+([Doi])',lambda m: m.group(1)+'B'+m.group(2),''.join(zparse(w)[1]))
    print('   shape',sh, flush=True)

    if sh in as_: print('shape already present'); break
    as_.add(sh); bs.add(sh)
open('extra_out.txt','w').write('\n'.join(sorted((as_|bs)-set(bshape)-set(argshape))))
