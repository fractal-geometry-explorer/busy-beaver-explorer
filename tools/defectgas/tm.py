import sys
def parse(s):
    T={}
    for i,g in enumerate(s.split('_')):
        for r in range(2):
            t=g[3*r:3*r+3]
            T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def run(s,steps,cb=None):
    T=parse(s);tape={};p=0;st=0
    for n in range(steps):
        r=tape.get(p,0);tr=T[(st,r)]
        if tr is None: return n,tape,p,st,True
        w,d,ns=tr;tape[p]=w;p+=d;st=ns
        if cb: cb(n,tape,p,st)
    return steps,tape,p,st,False
