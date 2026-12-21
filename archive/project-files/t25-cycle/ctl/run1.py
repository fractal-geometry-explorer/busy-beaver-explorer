import sys,time; sys.path.insert(0,'.')
from learn import *; from pctl import *
def wrap(D):
    n,d,acc=D
    def delta(q,x):
        if q=='e':
            if x==0: return None
            q=0
        t=d[(q,x)]
        return None if t==-1 else t
    return Dfa('e',delta)
if __name__=="__main__":
  big,ll=learn(['d2e6.txt','d2e8.txt'],12)
  DL=wrap(side_dfa(big['L'])); DR=wrap(side_dfa(big['R']))
  for K in map(int,sys.argv[1:]):
      t=time.time(); r,seen,h,par=search(DL,DR,K,limit=3_000_000)
      print(K,r,len(seen),round(time.time()-t,1), flush=True)
      if r=='HALT':
          c=h[0]; path=[]
          while c: path.append(c); c=par[c]
          for c in path[::-1][-12:]: print('  ','ABCDEF'[c[0]], show(c[1])[::-1], '|', show(c[2]))
