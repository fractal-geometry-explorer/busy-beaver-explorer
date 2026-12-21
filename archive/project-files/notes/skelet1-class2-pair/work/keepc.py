# Concrete T with R's cut digit c kept concrete (real start values); stand-in below c with value S.
# Two runs (S1, S2) in lockstep: compare the cut digit and everything above it after each event.
import sys,pickle,collections; sys.path.insert(0,'.')
from fastabs import fstep
TH=2**30
it0,a0,b0=pickle.load(open('abs_A_5000.pkl','rb'))
def mk(S):
    def trim(it,a,b,st):
        for i,x in enumerate(it):
            if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH:
                if len(it)==i+2 and it[i+1][1]>=S//2 and it[i+1][2]>=S//2 and it[i+1][0]==1 and st['kept']==i: return it,a,b
                if st['kept'] is not None and i!=st['kept']: st['moves']+=1
                st['kept']=i
                return it[:i+1]+[(1,S,S)], max(a,S+(a&1)), max(b,S+(b&1))
        return it,a,b
    return trim
S1,S2=2**40,2**41+2
t1,t2=mk(S1),mk(S2); st1={'kept':None,'moves':0}; st2={'kept':None,'moves':0}
A=list(t1(list(it0),a0,b0,st1)); B=list(t2(list(it0),a0,b0,st2))
diff=0; ex=None; C=collections.Counter()
N=int(sys.argv[1])
for n in range(N):
    try:
        *A,ra,_=fstep(*A); A=list(t1(*A,st1)); *B,rb,_=fstep(*B); B=list(t2(*B,st2))
    except Exception as e: print('stop',n,e); break
    k=st1['kept']
    if ra!=rb or k!=st2['kept'] or A[0][:k+1]!=B[0][:k+1]:
        diff+=1
        if ex is None: ex=(n,ra,rb,k,st2['kept'],[ (i,A[0][i],B[0][i]) for i in range(min(len(A[0]),len(B[0]))) if A[0][i]!=B[0][i]][:3])
    C[ra]+=1
    if n%500000==0: print(n,'diffs',diff,'moves',st1['moves'],flush=True)
print('events',n+1,'diffs',diff,'first',ex,'kept moves',st1['moves'],st2['moves']); print(C)
