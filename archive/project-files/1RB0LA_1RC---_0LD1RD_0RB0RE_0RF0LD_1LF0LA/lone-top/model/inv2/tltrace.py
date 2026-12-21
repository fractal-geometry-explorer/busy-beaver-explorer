exec(open('/home/user/work/model/model.py').read())
import sys
def show(L,R,q,n=60): return ''.join(map(str,reversed(L[:n])))+' ['+q+'] '+''.join(map(str,R[:n]))
def run(x,W=30,T=None):
    T=T or TAILS[0]
    L=list(reversed(TB_TL))+[1]*W   # L stored nearest-first: one() uses Lc+D with L[0] nearest? check
    return L
for x in [(4,4),(4,3),(2,4),(4,2)]:
  for D in [[1]*30,[1]*31]:
    L=TB_TL+D; R=btg(*x)+[1]+[1,1]+TAILS[0]+[0]*80; q='C'
    T=TAILS[0]; nd=len(D)
    for s in range(100000):
        k=len(R)-80-len(T)
        if q=='C' and R[k:k+len(T)]==T and s>0: print(x,len(D),'reached C at tail, L=',''.join(map(str,reversed(L))),'R0..k=',R[:k]); break
        t=tm[(q,R[0])]
        if t is None: print('HALT'); break
        w,d,n=t; R[0]=w
        if d=='R': L.insert(0,R.pop(0))
        else: R.insert(0,L.pop(0) if L else 0)
        q=n
    else: print(x,'timeout',show(L,R,q))
