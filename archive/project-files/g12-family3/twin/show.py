import sys
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    if s[0]!='-': tr[(i,b)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
N=int(sys.argv[1]);tape=bytearray(4000);p=2000;st=0
for t in range(N):
  b=tape[p]
  w,d,ns=tr[(st,b)];tape[p]=w;p+=d;st=ns
lo=min(i for i in range(4000) if tape[i]);hi=max(i for i in range(4000) if tape[i])
s=''.join('01'[x] for x in tape[lo:hi+1])
print(p-lo,'ABCDEF'[st]);print(s[:p-lo]+'['+s[p-lo]+']'+s[p-lo+1:])
