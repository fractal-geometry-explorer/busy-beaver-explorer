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
# real run set
real={}
tape={};p=0;s=0;lo=hi=0
for i in range(int(sys.argv[3])):
    left=''.join(str(tape.get(x,0)) for x in range(lo,p)).lstrip('0')
    right=''.join(str(tape.get(x,0)) for x in range(p,hi+1))
    if len(left)<=MAXL: real.setdefault((s,left,cls(right)),right)
    r=tape.get(p,0); w,d,ns=tm[(s,r)]; tape[p]=w; p+=d; s=ns; lo=min(lo,p); hi=max(hi,p)
start=(0,'',0); par={start:None}
dq=collections.deque([start])
while dq:
    c=dq.popleft(); s,left,r=c
    for b in (0,1):
        for r1 in pred.get((r,b),[]):
            tr=tm[(s,b)]
            if tr is None:
                path=[]; x=c
                while x: path.append(x); x=par[x]
                path.reverse()
                for i,x in enumerate(path):
                    if x not in real:
                        y=path[i-1]
                        print('deviation after',i-1,'steps of path; parent',('ABCDEF'[y[0]],y[1][-40:],y[2]),'real right',real[y][:60])
                        print('child',('ABCDEF'[x[0]],x[1][-40:],x[2]))
                        # representatives of preds
                        rep={0:''}; qq=collections.deque([0])
                        while qq:
                            u=qq.popleft()
                            for bb in (0,1):
                                v=T[u][bb]
                                if v not in rep: rep[v]=str(bb)+rep[u]; qq.append(v)
                        for bb in (0,1):
                            for rr in pred.get((y[2],bb),[]): print('  pred',bb,rr,'rep',rep.get(rr))
                        print('  real rest class',cls(real[y][1:]))
                        for z in path[i:]: print('   ',('ABCDEF'[z[0]],z[1][-30:],z[2],rep.get(z[2])))
                        break
                print('HALT path len',len(path)); sys.exit()
            w,d,ns=tr
            if d==1:
                nl=(left+str(w)).lstrip('0')
                if len(nl)>MAXL: continue
                nc=(ns,nl,r1)
            else:
                c2=left[-1] if left else '0'; nl=left[:-1]
                nc=(ns,nl,T[T[r1][w]][int(c2)])
            if nc not in par:
                par[nc]=c; dq.append(nc)
print('no halt',len(par))
