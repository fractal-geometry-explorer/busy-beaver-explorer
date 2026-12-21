import sys, pickle, re
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
from zparse import zparse
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
E0,E1=int(sys.argv[1]),int(sys.argv[2])
x=vx.VX(vx.M1); x.start()
fronts=Counter(); bshape=Counter(); argshape=Counter(); ctx={'b':None}
def shape(toks, keepall=False):
    s=''.join(toks)
    s=re.sub(r'([Doi])[Doi]+([Doi])',lambda m: m.group(1)+'B'+m.group(2),s)
    return s
seenb=set()
def rec(i,k=0):
    b=ctx['b']
    if b is None: return
    w=''.join(map(str,x.t)).rstrip('0')
    if w[b:] not in seenb:
        seenb.add(w[b:]); bshape[shape(zparse(w[b:])[1])]+=1
    if i<b:
        f=w[i:b]; j=0
        while f.startswith('00110') and len(f)>5: f=f[5:]; j+=1
        fronts[f]+=1
    else:
        argshape[shape(zparse(w[i:])[1])]+=1
vx.REC=lambda self,i,k=0: rec(i,k)
while x.round_no<4*E1:
    if x.round_no%4==0 and x.round_no>=4*E0:
        w=x.word(); m=0
        while w.startswith('00110',5*m): m+=1
        assert w[5*m:5*m+90]==F, (x.round_no, w[5*m:5*m+90])
        ctx['b']=5*m+89
    if ctx['b'] is not None: ctx['b']+=1
    x.round()
pickle.dump((fronts,bshape,argshape),open('fronts3_%d_%d.pkl'%(E0,E1),'wb'))
print('fronts',len(fronts)); print('body shapes',bshape.most_common()); print('body arg shapes',argshape.most_common())
