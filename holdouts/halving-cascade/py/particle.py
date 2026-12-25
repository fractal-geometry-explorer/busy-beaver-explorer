"""One doubled cell on alternating ground, fed by an arbitrary order of sweeps: its exact finite automaton for the trio
(README, section 7), and the smallest patterns on which the three machines answer differently (--diff).
Ground 0101..., N cells; the sweeps come in at the left in one of two phases and are reflected at the far right end."""
import sys
N=120
MS={'X':("1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF",(1,2,0),(5,0)),
    'Y':("1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC",(0,1,5),(4,5)),
    'Z':("1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE",(0,1,5),(4,5))}
def mk(name):
    M,(b,c,a),(f0,f1)=MS[name]; T={}
    for s,p in enumerate(M.split('_')):
        for r in (0,1):
            q=p[3*r:3*r+3]; T[s,r]=None if q[2]=='-' else (int(q[0]),1 if q[1]=='R' else -1,ord(q[2])-65)
    def run(t,x):
        t=list(t); s=((b,c)[x] if t[0] else (b,a)[x]); p=0; out=[]; n=0
        while True:
            if p<0: return tuple(t),out
            if p>=N:
                v=t[N-1]; ph={b:0 if v==1 else 1,c:2,a:3}.get(s); assert ph is not None,(s,v)
                out.append(ph); s=f0 if v==0 else f1; p=N-1; continue
            u=T[s,t[p]]; n+=1
            if u is None: return 'HALT',out
            if n>300000: return 'LONG',out
            t[p]=u[0]; p+=u[1]; s=u[2]
    return run
def shape(t):
    d=[(i,t[i]) for i in range(N-1) if t[i]==t[i+1]]
    return (tuple((i-d[0][0],c) for i,c in d), d[0][0]) if d else ((),0)
def place(sh,pos):
    t=[None]*N; dd={pos+i:c for i,c in sh}; p0=min(dd); t[p0]=dd[p0]
    for i in range(p0-1,-1,-1): t[i]=1-t[i+1]
    for i in range(p0+1,N): t[i]=t[i-1] if (i-1) in dd else 1-t[i-1]
    assert all(t[i]==c for i,c in dd.items()); return tuple(t)
def build(run,starts,cap=400):
    St={}; todo=[(s,p) for s in starts for p in range(4)]
    while todo and len(St)<cap:
        q=todo.pop()
        if q in St: continue
        t=place(q[0],56+q[1]); St[q]={}
        for x in (0,1):
            r,o=run(t,x)
            if isinstance(r,str): St[q][x]=(r,tuple(o)); continue
            sh,p=shape(r); St[q][x]=((sh,p%4),tuple(o),p-56-q[1]); todo.append((sh,p%4))
    return St
def nm(sh): return ' '.join('-+'[c]+str(i) for i,c in sh)
def diff(W=9):
    import itertools
    R={m:mk(m) for m in 'XYZ'}
    for w in range(1,W+1):
        bad=[]; total=0
        for mid in itertools.product((0,1),repeat=max(w-2,0)):
            cols=(1,)+mid+((1,) if w>1 else ())
            for v0 in (0,1):
                p=50; t=[0]*N; t[p]=v0
                for i in range(p-1,-1,-1): t[i]=1-t[i+1]
                for i in range(p+1,N): t[i]=t[i-1] if i-1-p<w and cols[i-1-p] else 1-t[i-1]
                word=''.join(map(str,t[p:p+w+1]))
                for x in (0,1):
                    total+=1
                    if len({str(R[m](tuple(t),x)) for m in R})>1: bad.append(word)
        print('width',w,'arrivals',total,'answered differently',len(bad),'all contain 0000:',all('0000' in b for b in bad))
if __name__=="__main__":
    if '--diff' in sys.argv: diff(); sys.exit()
    for m in 'XYZ':
        A=build(mk(m),[((0,1),),((0,0),)]); print(m,'states',len(A),'shapes',len({q[0] for q in A}))
        for q in sorted(A):
            if q[1]==0: print('  ',nm(q[0]),{x:(nm(v[0][0]) if v[0]!='HALT' and v[0]!='LONG' else v[0],'out',v[1],'move',v[2:]) for x,v in A[q].items()})
