import re,sys
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    if s[0]!='-': tr[(i,b)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
N=int(sys.argv[1]);tape=bytearray(4000);p=2000;st=0
W=re.compile(r'^(100|1000|1100|11000)*$')
worst={}
for t in range(N):
  b=tape[p]
  if t%50==0 or b and st==1:
    # right half from p+1 to last 1
    r=bytes(tape[p+1:]).rstrip(b'\0')
    s=''.join('01'[x] for x in r)
    for c in range(0,40):
      if W.match(s[c:]):break
    k=(st,b);worst[k]=max(worst.get(k,0),c)
  w,d,ns=tr[(st,b)];tape[p]=w;p+=d;st=ns
print(worst)
