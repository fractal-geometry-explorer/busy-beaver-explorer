import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
import collections
def tokR(R):
    out=[];i=0;n=len(R)
    while i<n:
        d=matchD(R,i)
        if d: out.append('D'); i+=d[1]; continue
        if g(R,i)==1 and g(R,i+1)==0: out.append('T'); i+=2; continue
        out.append(str(g(R,i))); i+=1
    return out
def tokL(L):
    out=[];i=0;n=len(L)
    while i<n:
        s=matchS(L,i)
        if s: out.append('S'); i+=s[1]; continue
        if g(L,i)==1 and g(L,i+1)==0: out.append('t'); i+=2; continue
        if g(L,i)==1 and g(L,i+1)==1: out.append('u'); i+=2; continue
        out.append(str(g(L,i))); i+=1
    return out
m=Mac(); N=int(sys.argv[1]); GR=collections.Counter(); GL=collections.Counter(); UR=collections.Counter(); UL=collections.Counter()
for it in range(N):
    m.step()
    if m.halt: print('HALT'); break
    if m.mode[0]=='mac' and it%97==0:
        r=tokR(m.R); l=tokL(m.L)
        for a,b in zip(['^']+r,r+['$']): GR[a+b]+=1
        for a,b in zip(['^']+l,l+['$']): GL[a+b]+=1
        UR[''.join(r[:6])]+=0
print('R bigrams',sorted(GR.items(),key=lambda x:-x[1]))
print('L bigrams',sorted(GL.items(),key=lambda x:-x[1]))
