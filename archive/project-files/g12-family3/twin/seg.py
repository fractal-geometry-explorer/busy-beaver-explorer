# For each rule window: simulate from B at q until B enters the tail (call) or exit; print segments.
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    tr[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
import sys
for w in sys.argv[1:]:
  cells=[int(c) for c in w];n=len(w);p=0;st=1;cnt=0;segs=[]
  while True:
    if p==-1: segs.append(('exit',cnt,'ABCDEF'[st],''.join(map(str,cells))));break
    if p==n:  # B entering tail
      assert st==1; segs.append(('call',cnt,''.join(map(str,cells))));cnt=0;p=n-1;st=2;continue
    wb,d,ns=tr[(st,cells[p])];cells[p]=wb;p+=d;st=ns;cnt+=1
  print(w,segs)
