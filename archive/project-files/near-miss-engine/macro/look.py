import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
def tokR(R):
    out=[];i=0;n=len(R)
    while i<n:
        d=matchD(R,i)
        if d: out.append('D%d'%d[0]); i+=d[1]; continue
        if g(R,i)==1 and g(R,i+1)==0: out.append('T'); i+=2; continue
        out.append('?%d'%g(R,i)); i+=1
    return out
def tokL(L):
    out=[];i=0;n=len(L)
    while i<n:
        if g(L,i)==1 and g(L,i+1)==0: out.append('x'); i+=2; continue
        if g(L,i)==1: out.append('y'); i+=1; continue
        out.append('0'); i+=1
    return out
if __name__=="__main__":
  m=Mac(); N=int(sys.argv[1]); P=int(sys.argv[2])
  for it in range(N):
      m.step()
      if m.mode[0]=='mac' and it%P==0:
          print(it,m.mode[1],''.join(tokL(m.L))[::-1][-0:],' || ',' '.join(tokR(m.R)))
  