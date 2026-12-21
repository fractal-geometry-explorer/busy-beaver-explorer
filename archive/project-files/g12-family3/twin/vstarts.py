import sys,collections
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    if s[0]!='-': tr[(i,b)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
N=int(sys.argv[1]);Z=5000;tape=bytearray(2*Z);p=Z;st=0;prevd=0;hi=Z
seen=collections.Counter()
for t in range(N):
  if st==1 and prevd==1:
    s=''.join('01'[x] for x in tape[p:hi+2])
    seen[s]+=1
  b=tape[p];w,d,ns=tr[(st,b)];tape[p]=w;p+=d;st=ns;prevd=d
  if w and p-d>hi: hi=p-d
import pickle;pickle.dump(seen,open('vstarts.pkl','wb'))
print(len(seen),sum(seen.values()))
