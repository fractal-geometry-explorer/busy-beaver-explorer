import sys
def parse(m):
    t={}
    for i,g in enumerate(m.split('_')):
        for b in range(2):
            s=g[3*b:3*b+3]
            t[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
    return t
def run(m,steps,cb=None):
    T=parse(m);tape={};p=0;s=0;lo=hi=0
    for n in range(steps):
        r=tape.get(p,0);x=T[(s,r)]
        if x is None: return ('halt',n)
        w,d,ns=x;tape[p]=w;
        if cb: cb(n,tape,p,s,d,ns)
        p+=d;s=ns;lo=min(lo,p);hi=max(hi,p)
    return tape,p,s,lo,hi
