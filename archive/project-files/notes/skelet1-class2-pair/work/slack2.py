import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
mins=collections.defaultdict(lambda:10**99); neg=collections.Counter()
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it); t,s=split(it); off=len(t)
    # segments inside the run: walls are d1 with u==1 ; Rof counted from the wall downward (MSB first)
    R=0; started=False
    for j,(kk,u,v) in enumerate(s):
        i=off+j
        if kk==1 and u<=1: R=0; started=True; continue   # wall: new segment starts below it
        Rd=2*R+1 if kk==0 else 2*R
        d=i-c
        if -3<=d<=12:
            sl=v-Rd; mins[d]=min(mins[d],sl)
            if sl<1: neg[d]+=1
        R=Rd
print('min v - R_d by depth relative to the cut:',{d:(m if abs(m)<10**6 else ('+' if m>0 else '-')+'2^%d'%abs(m).bit_length()) for d,m in sorted(mins.items())}); print('violations (v<R+1):',dict(neg))
