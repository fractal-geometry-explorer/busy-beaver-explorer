import sys
tm="1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE"
T={}
for i,g in enumerate(tm.split('_')):
  for b in (0,1):
    t=g[3*b:3*b+3]; T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1),t[2])
def V(x): return ('V',x)
def rnd(u, X='X', limit=100000):
  """K(u X): head at 0 in C on 0, u at 1..n, opaque X beyond. Returns (u', k) with K(u' V^k X), or reason."""
  n=len(u); tape={i+1:int(c) for i,c in enumerate(u)}; pos=0; s='C'; k=0
  for _ in range(limit):
    if pos==n+1:
      if s!='A': return ('fail',s)
      k+=1; pos=n; s='C'; continue
    if pos==-3 and s=='C':
      # shift: new u' is cells -2..n
      w=''.join(str(tape.get(i,0)) for i in range(-2,n+1))
      if tape.get(-3,0)!=0: return ('fail','lo')
      return (w,k)
    b=tape.get(pos,0); tr=T[(s,b)]
    if tr is None: return ('halt',)
    tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]
  return ('limit',)
if __name__=='__main__':
  for u in sys.argv[1:]: print(u, rnd(u))
def rnd_full(u,limit=10**7):
  tape={i+1:int(c) for i,c in enumerate(u)}; pos=0; s='C'; hi=len(u); t=0
  while t<limit:
    if pos==-3 and s=='C':
      hi=max(i for i in tape if tape[i]==1)
      return ''.join(str(tape.get(i,0)) for i in range(-2,hi+1)),t
    b=tape.get(pos,0); tr=T[(s,b)]
    if tr is None: return ('halt',t)
    tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; t+=1
  return None
