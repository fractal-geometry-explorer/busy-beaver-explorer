import sys
def parse(m):
    T={}
    for i,s in enumerate(m.split('_')):
        for b in (0,1):
            t=s[3*b:3*b+3]
            T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def run(m,steps,cb):
    T=parse(m); tape={}; pos=0; st=0; lo=hi=0
    for t in range(steps):
        r=T[(st,tape.get(pos,0))]
        if r is None: return t
        w,d,ns=r; tape[pos]=w; pos+=d; st=ns
        if pos>hi: hi=pos; cb(t+1,'R',st,tape,pos,lo,hi)
        if pos<lo: lo=pos; cb(t+1,'L',st,tape,pos,lo,hi)
    return None
if __name__=="__main__":
    m=sys.argv[1]; N=int(float(sys.argv[2]))
    def cb(t,side,st,tape,pos,lo,hi):
        s=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
        print(t,side,'ABCDEF'[st],pos-lo,s[:80] if side=='R' else s[:80])
    print(run(m,N,cb))
