import sys
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
tape={};pos=0;st=0;dir=0;hi=0;lo=0;minp=0;last=None
t1=int(sys.argv[1])
for t in range(t1):
    b=tape.get(pos,0); w,d,n=T[(st,b)]
    if d!=dir and dir==1 and pos>=hi-2:
        s=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
        k=pos-lo
        print(t,'ABCDEF'[st]+str(b),'leftreach',minp-pos, s[:k]+'['+s[k]+']'+s[k+1:])
        minp=pos
    dir=d;tape[pos]=w;pos+=d;st=n;hi=max(hi,pos);lo=min(lo,pos);minp=min(minp,pos)
