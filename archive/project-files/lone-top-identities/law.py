# check the steady-state level law on every overflow run of every round
import sys; sys.path.insert(0,'.')
from ev import *
from collections import Counter
def runs(lg):
    R=[];prev=None
    for kind,b,a,info in lg:
        if kind=='over':
            if prev=='over' and R and R[-1][0]==b[0]: R[-1][1].append(info[1])
            else: R.append([b[0],[info[1]]])
            prev='over'
        elif kind in ('even','inc','gap'): pass
        else: prev=None
    return R
def ulist(n,m):
    u=[10*n+51]
    while len(u)<m: u.append(16*u[-1]+27-6*n)
    return u
if __name__=='__main__':
  K=int(sys.argv[1]); W=W1(); C=Counter(); bad=[]
  for k in range(1,K+1):
      lg=derive_log(W)
      for n,Js in runs(lg):
          uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js))
          okA=[4**n-J==u for J,u in zip(Js,uA)]
          okB=[4*J+2*(n+1)-9==u for J,u in zip(Js,uB)]
          if all(okA): C[('A',n,'all')]+=1
          elif all(okB): C[('B',n,'all')]+=1
          else:
              pa=sum(1 for x in okA if x); pb=sum(1 for x in okB if x)
              C[('mixed',n,'A-prefix' if okA[0] else 'B-prefix' if okB[0] else 'none', len(Js)-max(pa,pb))]+=1
              bad.append((k,n,len(Js),okA,okB))
      W,_=predict(W)
  for c in sorted(C.items(),key=str): print(c)
  print('examples', [(b[0],b[1],b[2]) for b in bad[:60]])
