import sys
from sim import *
from parse import *
from lrle import rle
li=int(sys.argv[1]); NB=int(sys.argv[2]) if len(sys.argv)>2 else 12
tape,p,s,lo,hi=load(li); B0=p
r,toks=lparse_tokens(tape,lo,p-2,0)
if r>4 or s!='C': print(li,'skip',r,s); sys.exit()
# boundaries: cell index of the rightmost cell of each token, nearest first
bounds=[]; e=p-2
for tk in toks:
    w=tk.split(':')[1]; bounds.append((e,tk)); e-=len(w)
bounds.append((e,'END'))
sel=bounds[:NB]+bounds[-NB:]
seqs={b:[] for b,_ in sel}
t=0; ov=None
while t<2000000:
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT'); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    np_=p+tr[1]; ns=tr[2]; t+=1
    for b,_ in sel:
        if p==b+1 and np_==b: seqs[b].append('<'+ns)
        if p==b and np_==b+1: seqs[b].append('>'+ns)
    if ov is None and np_<lo: ov=t
    p=np_; s=ns
    if ov is not None and p==B0 : break
print(li,'t',t,'ov',ov,'state at engine',s)
for b,tk in sel: print(f'{b-B0:6d} {tk:10s}', ' '.join(seqs[b])[:150])
