import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
def tok(R,n=12):
    # decompose R outward into D words / other
    out=[];i=0
    while len(out)<n and i<len(R)+2:
        d=matchD(R,i)
        if d: out.append('D%d'%d[0]); i+=d[1]; continue
        if g(R,i)==1 and g(R,i+1)==0: out.append('T'); i+=2; continue
        out.append(str(g(R,i))); i+=1
    return ' '.join(out)
m=Mac(); N=int(sys.argv[1]); cur=None
for it in range(N):
    if m.mode[0]=='mac' and m.find() is None:
        cur=(it,m.mode[1],''.join(str(g(m.L,i)) for i in range(4)),tok(m.R),m.rawsteps, len(m.D0))
    m.step()
    if m.mode[0]=='mac' and cur:
        it0,md,l,r,rs,nd=cur
        print(it0,md,'L=',l,'R=',r,'| raw',m.rawsteps-rs,'D0s',m.D0[nd:],'-> ',m.mode[1],m.find(),'L=',''.join(str(g(m.L,i)) for i in range(12)),'R=',tok(m.R,6))
        cur=None
