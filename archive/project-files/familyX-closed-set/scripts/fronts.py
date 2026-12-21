import sys, pickle
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
E0,E1=int(sys.argv[1]),int(sys.argv[2])
x=vx.VX(vx.M1); x.start()
fronts=Counter(); body=Counter(); pref=Counter(); ctx={'b':None}
def rec(i,k=0):
    b=ctx['b']
    if b is None: return
    w=''.join(map(str,x.t))
    if i<b:
        f=w[i:b]; j=0
        while f.startswith('00110') and len(f)>5: f=f[5:]; j+=1
        fronts[f]+=1; pref[j>0]+=1
    else:
        body[((i-b)%4, w[i:i+4])]+=1
vx.REC=lambda self,i,k=0: rec(i,k)
while x.round_no<4*E1:
    if x.round_no%4==0 and x.round_no>=4*E0:
        w=x.word(); m=0
        while w.startswith('00110',5*m): m+=1
        assert w[5*m:5*m+90]==F, (x.round_no, w[5*m:5*m+90])
        ctx['b']=5*m+90-1   # round inserts a cell first? fixed below
    if ctx['b'] is not None: ctx['b']+=1 if x.round_no%4 else 1
    x.round()
print(len(fronts), sum(fronts.values()))
pickle.dump((fronts,body),open('fronts_%d_%d.pkl'%(E0,E1),'wb'))
print(body.most_common(20))
for f,c in sorted(fronts.items(), key=lambda a:len(a[0]))[:40]: print(c,f)
