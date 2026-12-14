"""Front safety with a nondeterministic clean word: run a synthetic word to the first C-return at boundary 0, then
replace the word by an oracle that answers B with E or C, E with F or C, A with F (one cell left of the word).
Explore all answer choices until the next phase start (visit with L=1) or a halt."""
import random,sys,collections
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from call import T
from parse import parse
ALLOW={1:(4,2),4:(5,2),0:(5,)}   # B->E/C, E->F/C, A->F
def snapshot(W):
    tape=collections.defaultdict(int); p=0; st=4; tape[1]=1; tape[2]=0
    for i,c in enumerate(W): tape[3+i]=int(c)
    pend=None
    for t in range(10**7):
        r=T.get((st,tape[p]))
        if r is None: return None
        old=p; tape[p]=r[0]; p+=r[1]; st=r[2]
        if r[1]==1 and p==3: pend=st
        if r[1]==-1 and old==3 and not (pend==1 and st==4):
            lo=min(tape); return tuple(tape[k] for k in range(lo,3)), p-lo, st
    return None
def explore(front, p, st, maxn=200000):
    seen=set(); stack=[(front,p,st)]; res=collections.Counter()
    while stack:
        f,p,st=stack.pop()
        if (f,p,st) in seen: continue
        seen.add((f,p,st))
        if len(seen)>maxn: res['budget']+=1; break
        f=list(f)
        while True:
            if p<0: f=[0]+f; p=0
            if p>=len(f):     # call into the word
                for a in ALLOW.get(st,()):
                    stack.append((tuple(f),len(f)-1,a))
                if st not in ALLOW: res['call%s'%'ABCDEF'[st]]+=1
                break
            r=T.get((st,f[p]))
            if r is None: res['HALT']+=1; break
            f[p]=r[0]; p+=r[1]; st=r[2]
            if st==4 and p==-1:
                # visit of the left end in E: phase start if the 1s run has length 1
                L=0
                while L<len(f) and f[L]==1: L+=1
                if L==1 and len(f)>1 and f[1]==0: res['phase']+=1; break
    return res,len(seen)
if __name__=="__main__":
  random.seed(int(sys.argv[1])); END='1001010110101'+'001'*3
  tot=collections.Counter()
  for it in range(int(sys.argv[2])):
      L=[]; S=0
      while S<random.randint(2,10):
          j=random.choice([1,1,1,2,2,3]); L.append((j,random.randint(0,1))); S+=j
      W=''.join('1'+str(x)+'1'*(2*j-1)+'0' for j,x in L)+END
      s=snapshot(W)
      if s is None: continue
      res,n=explore(*s)
      tot[tuple(sorted(res))]+=1
      if res['HALT'] and it<400: print('halt-possible', ''.join(map(str,s[0])), s[1], 'ABCDEF'[s[2]])
  print(tot)
