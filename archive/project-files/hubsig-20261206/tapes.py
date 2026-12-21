import sys
def parse(tm):
    T={}
    for s,g in enumerate(tm.split('_')):
        for r in (0,1):
            x=g[3*r:3*r+3]
            T[(s,r)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
    return T
def run(tm,n,mir=False):
    T=parse(tm); tape={}; p=0; s=0
    for t in range(n):
        tr=T[(s,tape.get(p,0))]
        if tr is None: break
        tape[p]=tr[0]; p+=tr[1]*(-1 if mir else 1); s=tr[2]
    lo=min(tape); hi=max(tape)
    return ''.join(str(tape.get(i,0)) for i in range(lo,hi+1)).strip('0'), s
if __name__=="__main__":
  for tm,mir in ((sys.argv[1],False),(sys.argv[2],sys.argv[3]=='1')):
    print(run(tm,int(sys.argv[4]),mir))
