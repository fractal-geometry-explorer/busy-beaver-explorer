import sys,re
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    if s[0]!='-': tr[(i,b)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
N=int(sys.argv[1]);Z=20000;tape=bytearray(2*Z);p=Z;st=0;stack=[];prevd=0;hi=Z
out=[]
for t in range(N):
  if st==1 and prevd==1:
    if not stack:
      s=''.join('01'[x] for x in tape[p:hi+1]).rstrip('0')
      m=re.match(r'((00110)*)',s);k=len(m.group(1))//5;r=s[5*k:]
      out.append((t,k,r))
    stack.append(p)
  b=tape[p];w,d,ns=tr[(st,b)];tape[p]=w;p+=d;st=ns;prevd=d
  if w and p-d>hi: hi=p-d
  while stack and p==stack[-1]-1: stack.pop()
for t,k,r in out: print(t,k,' '.join(r[i:i+4] for i in range(0,len(r),4)))
