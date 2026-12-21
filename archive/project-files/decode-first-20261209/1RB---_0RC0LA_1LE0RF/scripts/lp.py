M="1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"
T={}
for i,s in enumerate(M.split('_')):
    for b in (0,1):
        t=s[3*b:3*b+3]
        T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
import itertools
# pair cells at positions 0,1 (first,second). head starts at 1 (second) or 0, in state s. run until head<0 or head>1
for s in range(6):
  for h0 in (0,1):
    for a,b in itertools.product((0,1),repeat=2):
        tape={0:a,1:b};h=h0;st=s;n=0;ok=True
        while 0<=h<=1:
            tr=T[(st,tape[h])]
            if tr is None: ok=False;break
            w,d,ns=tr;tape[h]=w;h+=d;st=ns;n+=1
        print("ABCDEF"[s],h0,(a,b),'->',(tape[0],tape[1]),"ABCDEF"[st] if ok else 'HALT',h,n)
