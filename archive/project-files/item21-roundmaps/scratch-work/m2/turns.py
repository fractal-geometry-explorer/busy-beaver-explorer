import sys,re
sys.path.insert(0,'/home/user/work')
from sim3 import parse
from bits import enc
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
def comp(s):
    s=re.sub(r'(?:0111){2,}', lambda m:' b^%d '%(len(m.group(0))//4), s)
    s=re.sub(r'(?:01){2,}', lambda m:' a^%d '%(len(m.group(0))//2), s)
    s=re.sub(r'(?:10){2,}', lambda m:' c^%d '%(len(m.group(0))//2), s)
    return s
if __name__=="__main__":
  bl=list(map(int,sys.argv[1:]))
  T=parse(M2); w=enc(bl); tape={i:1 for i,c in enumerate(w) if c=='1'}; h=0;q='E';n=0;dirn=0;lastturn=0
  hist=[]
  while n<10**7:
      s=tape.get(h,0); t=T[(q,s)]
      if t is None: print('HALT'); break
      wr,d,q2=t
      if wr: tape[h]=1
      else: tape.pop(h,None)
      if d!=dirn and n-lastturn>30:
          lo=min(tape);hi=max(tape)
          st=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
          pos=h-lo
          print(n,q,'dir',dirn,'->',d,'pos',pos,'/',hi-lo, comp(st[:max(pos,0)])+' ['+q+'] '+comp(st[max(pos,0):]))
      if d!=dirn: lastturn=n
      dirn=d
      h+=d; n+=1; q=q2
      if q=='E' and h<min(tape): print(n,'END'); break
  