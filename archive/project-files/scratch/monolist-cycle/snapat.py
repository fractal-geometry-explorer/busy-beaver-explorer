import sys
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
tape=bytearray(1<<16);pos=1<<15;st=0;lo=hi=pos
ts=sorted(int(a) for a in sys.argv[1:]);t=0
for tt in ts:
    while t<tt:
        b=tape[pos]; w,d,n=T[(st,b)]; tape[pos]=w;pos+=d;st=n;t+=1;lo=min(lo,pos);hi=max(hi,pos)
    s=''.join('01'[c] for c in tape[lo:hi+1]); k=pos-lo
    print(t,'ABCDEF'[st], s[:k]+' '+'ABCDEF'[st]+'> '+s[k:])
