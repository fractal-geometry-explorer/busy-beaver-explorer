exec(open('odd2.py').read().split('C=collections')[0])
import collections,itertools
mids=['']+[''.join(x) for n in (1,2) for x in itertools.product(['10','00','01','11'],repeat=n)]
C=collections.Counter(); bad=[]
def explain(c,b):
    p=[c[j:j+2] for j in range(1,len(c),2)]
    out,st,i=sweep(p,'B')
    st0='B'; outR=[]
    for j in range(len(p)-1,i,-1):
        o,st0=T[(st0,p[j])]; outR.append(o)
    outR=outR[::-1]; outR[-1]='00'
    found=[]
    for v,Lp in ((0,[c[j:j+2] for j in range(0,2*i,2)]),(1,[c[j:j+2] for j in range(0,2*i+2,2)])):
     for X in 'FBED':
      for fix in (0,1):
        o2=list(outR)
        if fix and o2: o2[0]='10' if o2[0]=='00' else '00'
        outL,fin,stop=sweep(Lp,X)
        if outL is None or fin not in PRE: continue
        for m in mids:
          if PRE[fin]+''.join(outL)+m+''.join(o2)==b: found.append((v,X,fix,m))
    return st,i,found
if __name__=='__main__':
  for k in range(len(R)-1):
    c=R[k][1]; b=R[k+1][1]
    if len(c)%2==0: continue
    st,i,found=explain(c,b)
    C[(st,tuple(found[:4]))]+=1
    if not found: bad.append((k,st,i))
  for k,v in sorted(C.items(),key=str): print(v,k)
  for k,st,i in bad[:8]:
    print(k,st,i,len(R[k][1]),len(R[k+1][1])); print(' c',R[k][1][:50]); print(' b',R[k+1][1][:50])
