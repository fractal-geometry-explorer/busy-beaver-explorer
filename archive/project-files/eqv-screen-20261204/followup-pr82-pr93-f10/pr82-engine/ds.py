import sys
def parse(s):
    t={}
    for i,g in enumerate(s.split('_')):
        for b in range(2):
            x=g[3*b:3*b+3]
            t[(chr(65+i),b)]=None if x[2] in '-Z' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
    return t
def run(tmstr,n,start='A',rec_cb=None):
    t=parse(tmstr); tape={}; p=0; q=start; mx=0; recs=[]
    for i in range(n):
        s=tape.get(p,0); tr=t[(q,s)]
        if tr is None: return ('halt',i,q,p,tape,recs)
        tape[p]=tr[0]; p+=tr[1]; q=tr[2]
        if p>mx:
            mx=p; recs.append((i+1,q,p,dict(tape)) if rec_cb else (i+1,q,p))
    return ('run',n,q,p,tape,recs)
def show(tape,p,q,lo=None,hi=None):
    ks=[k for k,v in tape.items() if v]
    lo=min(ks+[p]) if lo is None else lo; hi=max(ks+[p]) if hi is None else hi
    return ''.join((('['+q+str(tape.get(i,0))+']') if i==p else str(tape.get(i,0))) for i in range(lo,hi+1))
