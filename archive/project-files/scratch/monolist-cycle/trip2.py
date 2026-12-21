import sys,re
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
tape=bytearray(1<<20);o=1<<19;pos=o;st=0;dir=0;hi=o;lo=o;minp=o;last=None;lt=0
t1=int(sys.argv[1]); pat=re.compile(sys.argv[2]); shown=0
for t in range(t1):
    b=tape[pos]; w,d,n=T[(st,b)]
    if d!=dir and dir==1 and pos>=hi-2 and st==2 and b==0:
        s=tape[lo:pos].decode() if False else ''.join('01'[c] for c in tape[lo:pos])
        if last is not None and shown<int(sys.argv[3]):
            print(t-lt,minp-pos,last[-70:]); print('   ->',s[-70:]); shown+=1
        last=s if pat.search(s) else None; lt=t; minp=pos
    dir=d;tape[pos]=w;pos+=d;st=n;hi=max(hi,pos);lo=min(lo,pos);minp=min(minp,pos)
