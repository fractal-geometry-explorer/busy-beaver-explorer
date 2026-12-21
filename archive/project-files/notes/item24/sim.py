import sys
T="1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB"
def parse(s):
    t={}
    for i,g in enumerate(s.split('_')):
        for r in (0,1):
            x=g[3*r:3*r+3]
            t[('ABCDEF'[i],r)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
    return t
tm=parse(T)
def run(n,cb=None):
    tape={};p=0;s='A';lo=hi=0
    for i in range(n):
        r=tape.get(p,0);tr=tm[(s,r)]
        if tr is None: print("HALT",i);return
        w,d,ns=tr;tape[p]=w;p+=d;s=ns
        if p<lo: lo=p; cb and cb(i+1,tape,p,s,lo,hi,'L')
        if p>hi: hi=p; cb and cb(i+1,tape,p,s,lo,hi,'R')
    return tape,p,s
def show(tape,p,s,lo,hi):
    out=[]
    for x in range(lo,hi+1):
        c=str(tape.get(x,0))
        if x==p: out.append(s+'>'+c)
        else: out.append(c)
    return ' '.join(out) if len(out)<0 else ''.join(o if len(o)==1 else '['+o+']' for o in out)
if __name__=="__main__":
    n=int(sys.argv[1])
    run(n,lambda i,t,p,s,lo,hi,side: print(i,side,show(t,p,s,lo,hi)))
