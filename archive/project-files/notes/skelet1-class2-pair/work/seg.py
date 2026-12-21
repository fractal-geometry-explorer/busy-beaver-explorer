import re,sys
from tm10 import *
def sepword(s):
    # s string; tokens: maximal (10)^n blocks, separators between
    out=[]; i=0; cur=''
    while i<len(s):
        if s.startswith('10',i):
            j=i
            while s.startswith('10',j): j+=2
            out.append(cur); out.append((j-i)//2); cur=''; i=j
        else: cur+=s[i]; i+=1
    out.append(cur)
    return out
def fmt(sw): return ' '.join((x if isinstance(x,str) else ('(%d)'%x)) for x in sw if x!='')
if __name__=="__main__":
  ds=eval(sys.argv[1]); a,b=int(sys.argv[2]),int(sys.argv[3]); N=int(sys.argv[4])
  s=Kstr(ds,a,b); prev=None
  for i in range(N):
      r=run_to_K(s)
      if r[0] in('HALT','TIMEOUT'): print(r); break
      s=r[0]; sw=sepword(s); key=tuple(x for x in sw if isinstance(x,str))
      if key!=prev: print(i,fmt(sw)); prev=key
