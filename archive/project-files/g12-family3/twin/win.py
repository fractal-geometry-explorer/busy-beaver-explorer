import sys,itertools
T=sys.argv[1] if len(sys.argv)>1 else "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    tr[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
def run(w,maxsteps=10000):
  # tape: list of bits for window positions 0..len-1; tail beyond = ('T',k) symbolic: k = number of V applied
  cells=list(w);n=len(w);tail=0;p=0;st=1;calls=[]
  # first step is B at 0 (visit start)
  first=True
  for t in range(maxsteps):
    if p==-1: return ('exit','ABCDEF'[st],''.join(map(str,cells)),tail,calls)
    if p>=n:
      if tail==0 and p==n: return ('need',)
      return ('need',) if tail==0 else ('readV',p,'ABCDEF'[st])
    if (not first) and st==1 and p<n and prevd==1 and all(True for _ in [0]):
      pass
    b=cells[p];x=tr[(st,b)]
    if x is None: return ('HALT','ABCDEF'[st],p)
    wb,d,ns=x;cells[p]=wb;prevd=d;first=False
    if d==1 and ns==1 and p+1==n:
      # B enters the tail: nested visit
      if tail==0 or True:
        calls.append(''.join(map(str,cells)));tail+=1;st=2;p=n-1  # returns at n-1 in state C (assumed)
        continue
    p+=d;st=ns
  return ('loop',)
L=int(sys.argv[2]) if len(sys.argv)>2 else 10
res={}
def explore(w):
  r=run(w)
  if r[0] in ('need','readV') and len(w)<L:
    for b in (0,1): explore(w+[b])
  else: res[''.join(map(str,w))]=r
explore([])
for k,v in sorted(res.items(),key=lambda x:(len(x[0]),x[0])): print(k,v)
