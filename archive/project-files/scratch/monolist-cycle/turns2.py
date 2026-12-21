import sys,re
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
tape=bytearray(1<<16);pos=1<<15;st=0;lo=hi=pos;dir=0
t0,t1=int(sys.argv[1]),int(sys.argv[2]); W=int(sys.argv[3]) if len(sys.argv)>3 else 60
def tl(s): return re.sub(r'(([a-d])\2+)', lambda m:m.group(2)+'^'+str(len(m.group(1))), re.sub(r'(1110|110)', lambda m:{'1110':'d','110':'c'}[m.group(1)], s))
def tr(s): return re.sub(r'(([a-d])\2+)', lambda m:m.group(2)+'^'+str(len(m.group(1))), re.sub(r'(0001|001)', lambda m:{'0001':'b','001':'a'}[m.group(1)], s))
for t in range(t1):
    b=tape[pos]; w,d,n=T[(st,b)]
    if t>=t0 and d!=dir:
        s=''.join('01'[c] for c in tape[lo:hi+1]); k=pos-lo
        print(t,tl(s[:k])[-W:],'ABCDEF'[st]+'>',tr(s[k:])[:W])
    dir=d;tape[pos]=w;pos+=d;st=n;lo=min(lo,pos);hi=max(hi,pos)
