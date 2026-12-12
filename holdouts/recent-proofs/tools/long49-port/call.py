import sys
def parse(s):
    T={};st="ABCDEF"
    for i,g in enumerate(s.split('_')):
        for b in (0,1):
            t=g[3*b:3*b+3]
            T[(st[i],b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
    return T
def call(T,r,limit=10**6):
    tape={-2:0,-1:1}
    for i,c in enumerate(r): tape[i]=c
    pos,q=0,'B'
    for _ in range(limit):
        if pos<=-3:
            if q=='C' and pos==-3 and tape.get(-2,0)==1 and tape.get(-1,0)==0:
                n=max([k for k in tape if tape[k]==1]+[-1])
                return [tape.get(i,0) for i in range(0,n+1)]
            return ('bad-exit',q,pos)
        t=T[(q,tape.get(pos,0))]
        if t is None: return ('halt',q,pos)
        w,d,q2=t; tape[pos]=w; pos+=d; q=q2
    return ('timeout',)
def runk(T,r,k):
    for _ in range(k):
        r=call(T,r)
        if not isinstance(r,list): return r
    return r
def s(w): return ''.join(map(str,w)) if isinstance(w,list) else str(w)
if __name__=='__main__':
    T=parse(sys.argv[1]); r=[int(c) for c in sys.argv[2]]; k=int(sys.argv[3]) if len(sys.argv)>3 else 1
    for i in range(k):
        r=call(T,r); print(i+1,s(r))
        if not isinstance(r,list): break
