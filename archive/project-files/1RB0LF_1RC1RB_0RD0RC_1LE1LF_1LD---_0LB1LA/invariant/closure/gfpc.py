"""Greatest fixed point of (K, Z, counter word) states closed under sweeps with no halt,
for 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA. K and Z exact below T, else residue mod 4."""
import sys,time,pickle,functools
sys.path.insert(0,'/tmp/inv/cl')
import rel, fix
from fix import DFA, ALL, minimize, normalize, intersect, equal, tiles, TB
T=16; JCAP=40; BIGONLY=False; MOD=8
NONE=DFA([[0,0]],set())

def conc(a):
    return a[1] if a[0]=='E' else T+a[1]
def absv(v):
    return ('E',v) if v<T else ('B',v%MOD)
def shift(a,d):
    if a[0]=='E':
        v=a[1]+d
        return None if v<0 else {absv(v)}
    if BIGONLY: return {('B',(a[1]+d)%MOD)}
    m0=T+a[1]; out=set()
    v=m0+d
    while v<T:
        if v>=0: out.add(('E',v))
        v+=MOD
    out.add(('B',(a[1]+d)%MOD))
    return out

@functools.lru_cache(maxsize=None)
def right(Kc,Zc):
    out=[]
    def go(tape,p,s,hi,cs,started):
        steps=0
        while True:
            if p<0:
                if len(cs)+2>rel.LMAX: return
                for g in range(6): go(list(tape),0,g,hi,cs+(('L',s),('R',g)),True)
                return
            r=tape[p]
            if started and s==2 and r==0 and p>=hi:
                q=p; Z2=0
                while q>=0 and tape[q]==0: Z2+=1; q-=1
                K2=0
                while q>=0 and tape[q]==1: K2+=1; q-=1
                out.append((cs,tuple(tape[:q+1]),K2,Z2)); return
            e=TB[s,r]
            if e is None: return
            tape[p]=e[0]; p+=e[1]; s=e[2]; steps+=1; started=True
            if p>hi: hi=p
            if p>=len(tape)-1: tape.append(0)
            if steps>10**5: return
    tape=[1]*Kc+[0]*Zc+[0]*16
    go(tape,Kc+Zc-1,2,Kc+Zc-1,(),False)
    return tuple(out)

CAP=2
def succ(tag,K2,Z2,j):
    """set of successor tags (Ka,Za,c), c = sweeps since the last phase change capped at CAP. None if impossible."""
    Ka,Za,c0=tag; Kc,Zc=conc(Ka),conc(Za)
    change = Z2<Zc
    if isinstance(j,tuple):
        # many merged ones: new block is long
        if change: return None
        res=(Ka[1] if Ka[0]=='B' else Ka[1]) + K2 + j[1] - Kc
        Ks={('B',res%MOD)}
    else:
        if change:
            Ks=shift(Za,K2+j-Zc)
        else:
            Ks=shift(Ka,K2+j-Kc)
    if Ks is None: return None
    if change: Zs={absv(Z2)}
    else:
        Zs=shift(Za,Z2-Zc)
        if Zs is None: return None
    c1 = 0 if change else min(c0+1,CAP)
    return frozenset((k,z,c1) for k in Ks for z in Zs)

TGT={}
def target(S,succs):
    if succs not in TGT:
        D=ALL
        for t in succs:
            D=minimize(intersect(D,S.get(t,NONE)))
        TGT[succs]=normalize(D)
    return TGT[succs]

def pre(S,tag):
    Ka,Za=tag[0],tag[1]; Kc,Zc=conc(Ka),conc(Za)
    starts=set()
    for cs,sc,K2,Z2 in right(Kc,Zc):
        if sc and sc[-1]==0:
            ss=succ(tag,K2,Z2,0)
            if ss is None: continue
            D=target(S,ss); q=D.run(D.i,list(reversed(sc)))
            starts.add((cs,('T',ss),q))
        else:
            assert not sc
            starts.add((cs,('O',K2,Z2,0),None))
    def adv(mode,q,a2):
        if mode[0]=='T':
            return mode,TGT[mode[1]].d[q][a2]
        _,K2,Z2,j=mode
        if a2==1:
            if isinstance(j,tuple): j2=('big',(j[1]+1)%MOD)
            else: j2=j+1 if j+1<JCAP else ('big',(j+1)%MOD)
            return ('O',K2,Z2,j2),None
        ss=succ(tag,K2,Z2,j)
        if ss is None: return None,None
        D=target(S,ss)
        return ('T',ss),D.d[D.i][0]
    def acc(mode,q):
        if mode is None: return False
        if mode[0]=='T': return q in TGT[mode[1]].F
        _,K2,Z2,j=mode
        ss=succ(tag,K2,Z2,j)
        if ss is None: return False
        D=target(S,ss); return D.i in D.F
    init=frozenset(starts)
    idx={init:0}; st=[init]; delta=[]; F=set(); i=0
    while i<len(st):
        X=st[i]; row=[]
        for a in (0,1):
            Y=set()
            for cs,mode,q in X:
                if cs=='DONE':
                    m2,q2=adv(mode,q,a)
                    if m2 is not None: Y.add(('DONE',m2,q2))
                    continue
                for (a2,lcs,h) in tiles(a,cs):
                    if h: continue
                    m2,q2=adv(mode,q,a2)
                    if m2 is None: continue
                    Y.add(('DONE' if lcs==() else lcs, m2, q2))
            Y=frozenset(Y)
            if Y not in idx: idx[Y]=len(st); st.append(Y)
            row.append(idx[Y])
        delta.append(row)
        if any(cs=='DONE' and acc(mode,q) for cs,mode,q in X): F.add(i)
        i+=1
        if i>400000: raise RuntimeError("too big")
    return normalize(minimize(DFA(delta,F,0)))

def reachable_tags(start):
    seen={start}; st=[start]
    while st:
        t=st.pop()
        Kc,Zc=conc(t[0]),conc(t[1])
        for cs,sc,K2,Z2 in right(Kc,Zc):
            js=[0] if (sc and sc[-1]==0) else list(range(0,JCAP))+[('big',r) for r in range(4)]
            for j in js:
                ss=succ(t,K2,Z2,j)
                if ss:
                    for u in ss:
                        if u not in seen: seen.add(u); st.append(u)
    return seen

if __name__=="__main__":
    start=(('E',2),('E',1))
    t0=time.time()
    tags=sorted(reachable_tags(start))
    print("tags",len(tags),round(time.time()-t0),flush=True)
    S={t:ALL for t in tags}
    for it in range(100):
        t0=time.time(); TGT.clear(); S2={}
        for t in tags:
            S2[t]=normalize(minimize(intersect(S[t],pre(S,t))))
        changed=[t for t in tags if not equal(S[t],S2[t])]
        empty=[t for t in tags if not minimize(S2[t]).F]
        print("iter",it,"changed",len(changed),"empty",len(empty),"max states",max(len(S2[t].d) for t in tags),"time",round(time.time()-t0),flush=True)
        S=S2
        pickle.dump({t:(S[t].d,S[t].F,S[t].i) for t in tags},open('/tmp/inv/cl/gfp_S.pkl','wb'))
        if not changed: print("FIXED POINT"); break
