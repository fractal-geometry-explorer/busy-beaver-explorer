import sys,itertools
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    if s[0]!='-': tr[(i,b)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
N=int(sys.argv[1]);K=int(sys.argv[2]);tape=bytearray(6000);p=3000;st=0
# for each factor of length K: max distance from head (start index) on right side, per state
facs=[''.join(x) for x in itertools.product('01',repeat=K)]
far={}
for t in range(N):
  b=tape[p]
  if t%3==0 and st in (1,5):
    r=''.join('01'[x] for x in tape[p+1:p+200])
    seen=set()
    for i in range(len(r)-K,-1,-1):
      f=r[i:i+K]
      if f not in seen:
        seen.add(f);far[f]=max(far.get(f,-1),i)
  w,d,ns=tr[(st,b)];tape[p]=w;p+=d;st=ns
for f in facs: print(f,far.get(f))
