import sys
T=sys.argv[2] if len(sys.argv)>2 else "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    if s[0]!='-': tr[(i,b)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
Z=3000;tape=bytearray(2*Z);p=Z;st=0;stack=[];prevd=0;N=int(sys.argv[1])
def show(tag,t):
  nz=[i for i in range(2*Z) if tape[i]];lo=min(nz+[p]);hi=max(nz+[p])
  s=''.join('01'[x] for x in tape[lo:hi+1]);k=p-lo
  print(tag,t,p-Z,'ABCDEF'[st],s[:k]+'['+s[k]+']'+s[k+1:])
intop=False
for t in range(N):
  if st==1 and prevd==1:
    if not stack: show('TOPSTART',t); intop=True
    stack.append(p)
  b=tape[p];w,d,ns=tr[(st,b)];tape[p]=w;p+=d;st=ns;prevd=d
  while stack and p==stack[-1]-1:
    stack.pop()
    if not stack: show('TOPEND',t+1)
  if not stack and t>300 and t<2000: show('  ',t+1)
