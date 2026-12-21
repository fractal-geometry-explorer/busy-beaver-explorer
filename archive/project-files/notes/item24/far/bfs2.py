import sys,collections
TM="1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB"
def parse(s):
    t={}
    for i,g in enumerate(s.split('_')):
        for r in (0,1):
            x=g[3*r:3*r+3]
            t[(i,r)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
    return t
tm=parse(TM)
L=open(sys.argv[1]).read().split('\n'); n=int(L[0].split()[2]); T=[tuple(map(int,L[1+i].split())) for i in range(n)]
pred=collections.defaultdict(list)
for r in range(n):
    for b in (0,1): pred[(T[r][b],b)].append(r)
def cls(w):
    r=0
    for ch in reversed(w): r=T[r][int(ch)]
    return r
MAXL=int(sys.argv[2])
# config: (state,left,r, concrete right word or None if deviated)
start=(0,'',0); par={start:None}; conc={start:''}
dq=collections.deque([start])
while dq:
    c=dq.popleft(); s,left,r=c; cw=conc[c]
    for b in (0,1):
        for r1 in pred.get((r,b),[]):
            # concrete continuation
            ncw=None
            if cw is not None:
                cb=int(cw[0]) if cw else 0
                rest=cw[1:] if cw else ''
                if cb==b and cls(rest)==r1: ncw=rest
            tr=tm[(s,b)]
            if tr is None:
                path=[]; x=c
                while x: path.append(x); x=par[x]
                for x in reversed(path): print('ABCDEF'[x[0]],x[1][-40:],'|',x[2],conc[x])
                print('HALT'); sys.exit()
            w,d,ns=tr
            if d==1:
                nl=left+str(w)
                if len(nl)>MAXL: continue
                nc=(ns,nl,r1); nconc=ncw
            else:
                c2=left[-1] if left else '0'; nl=left[:-1]
                nc=(ns,nl,T[T[r1][w]][int(c2)]); nconc=None if ncw is None else c2+str(w)+ncw
                if nconc is not None and not left: pass
            if nc not in par:
                par[nc]=c; conc[nc]=nconc; dq.append(nc)
            elif conc[nc] is None and nconc is not None: conc[nc]=nconc
print('no halt',len(par))
