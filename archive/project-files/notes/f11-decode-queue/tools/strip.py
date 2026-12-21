import sys, collections
from sea import run, canon, prim
def labels(t,maxp):
    n=len(t); best=[None]*n
    for p in range(1,maxp+1):
        i=0
        while i+p<n:
            if t[i]==t[i+p]:
                j=i
                while j+p<n and t[j]==t[j+p]: j+=1
                L=j-i+p
                if L>=max(4*p,16):
                    w=canon(t[i:i+p])
                    if len(w)==p:
                        for k in range(i,i+L):
                            if best[k] is None: best[k]=w
                i=j+1
            else: i+=1
    return best
if __name__=='__main__':
  m=sys.argv[1]; maxp=int(sys.argv[2]); steps=[int(float(x)) for x in sys.argv[3:]]
  for h,t in run(m,steps):
      if t is None: print(h);continue
      b=labels(t,maxp); n=len(t); c=collections.Counter(b)
      sym={None:'.'}; keys=[w for w,_ in c.most_common() if w]
      for i,w in enumerate(keys[:20]): sym[w]='abcdefghijklmnopqrst'[i]
      B=60; s=''
      for k in range(B):
          seg=b[k*n//B:(k+1)*n//B]; w=collections.Counter(seg).most_common(1)[0][0]; s+=sym.get(w,'?')
      hp=int(h[2])*B//n; s=s[:hp]+'|'+s[hp:]
      print(f"{h[1]:>11} n={n:6} st={h[3]} {s}  ", ' '.join(f"{sym[w]}={w}:{100*c[w]//n}" for w in keys[:6]), f".:{100*c[None]//n}")
