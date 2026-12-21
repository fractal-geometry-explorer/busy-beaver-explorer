import sys,pickle,itertools,collections
sys.path.insert(0,'/tmp/inv/cl'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import ng2, gfp
from ng2 import D3
ng2.DIRECTZERO=True; gfp.BIGONLY=False
import phasemap as P
def cap(L,C): return L if L<C else C+(L-C)%4
def sig(w,R,C):
    r=[len(list(g)) for a,g in itertools.groupby(w)]
    # w canonical (starts with 1) ; runs alternate from 1; reversed order from right
    rr=r[::-1]
    lastbit = w[-1] if w else None
    s=tuple(cap(L,C) for L in rr[:R])
    return (lastbit, s, len(rr)<=R)
PFX=collections.defaultdict(set)
def psig(w,Pn,C):
    r=[len(list(g)) for a,g in itertools.groupby(w)]
    return tuple(cap(L,C) for L in r[:Pn])
def collect(R,C,ph0,ph1):
    S=collections.defaultdict(set); words=collections.defaultdict(list)
    n,t,K,Z,w=0,2,2,1,b""; ph=0; cnt=0
    while True:
        if ph>=ph0 and K>=2 and K%8 in (1,2,5,6):
            S[K%8].add(sig(w,R,C)); PFX[K%8].add(psig(w,PN,C)); cnt+=1
            if cnt%53==0: words[K%8].append(bytes(w))
        w2,K2,Z2,dt=P.full_sweep(w,K,Z)
        if Z2==1 and K2>K:
            ph+=1
            if ph>=ph1: break
        w,K,Z=w2,K2,Z2
    return S,words
def jdfa(sigs,R,C,pfx=frozenset()):
    # reads reversed word, then marker 2. state: ('R', runs_so_far(tuple), cur_bit, cur_len) for first R runs; then ('T',cur_bit,cur_len) tail checking no lone 1
    idx={}; st=[]; delta=[]
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('X'); acc=get('A'); s0=get(('R',(),None,0))
    lastbits={sg[0] for sg in sigs}
    def ok_prefix(runs,complete):
        return any(sg[1][:len(runs)]==runs and (not complete or (sg[2] and len(sg[1])==len(runs))) for sg in sigs)
    i=0
    while i<len(st):
        s=st[i]
        if s in ('X','A'): delta[i]=[dead]*3; i+=1; continue
        row=[]
        if s[0]=='R':
            _,runs,bit,L=s
            for a in (0,1,2):
                if a==2:
                    # end of word: current run closes; word must start with 1 (bit==1) or be leading zeros
                    if bit is None: row.append(dead); continue
                    fr = runs+(cap(L,C),) if bit==1 else runs
                    if bit==1 and L==1: row.append(dead); continue
                    # leading zeros: drop the zero run
                    if bit==0: fr=runs
                    full=[sg for sg in sigs if sg[2] and sg[1]==fr]
                    row.append(acc if full else dead); continue
                if bit is None:
                    if a not in lastbits: row.append(dead); continue
                    row.append(get(('R',(),a,1))); continue
                if a==bit:
                    row.append(get(('R',runs,bit,min(L+1,C+4) if L+1<C+4 else C+((L+1-C)%4)))); continue
                # run ends
                if bit==1 and L==1: row.append(dead); continue
                nr=runs+(cap(L,C),)
                if not ok_prefix(nr,False): row.append(dead); continue
                if len(nr)==R:
                    # signature fixed; must be a signature with more runs (not complete) or exactly R with more
                    if not any(sg[1]==nr and not sg[2] for sg in sigs): row.append(dead); continue
                    row.append(get(('T',a,1,())))
                else:
                    row.append(get(('R',nr,a,1)))
        else:
            _,bit,L,win=s
            for a in (0,1,2):
                if a==2:
                    if bit==1 and L<2: row.append(dead); continue
                    full=((cap(L,C),)+win) if bit==1 else win
                    row.append(acc if full[:PN] in pfx else dead); continue
                if a==bit: row.append(get(('T',bit,min(L+1,C+4) if L+1<C+4 else C+((L+1-C)%4),win))); continue
                if bit==1 and L==1: row.append(dead); continue
                nw=((cap(L,C),)+win)[:PN] if bit==1 or True else win
                if bit==0: nw=((cap(L,C),)+win)[:PN]
                row.append(get(('T',a,1,nw)))
        delta[i]=row; i+=1
    return ng2.minimize3(D3(delta,{acc},s0))
def check(J):
    def target_of(t):
        Ka,Za=t
        if Za[1]%4!=1: return None
        if Ka[0]=='E':
            K=Ka[1]
            if K<2 or K%8 not in J: return None
            return J[K%8]
        return J.get(Ka[1])
    zs=[('E',1),('E',5),('E',9),('E',13),('B',1),('B',5)]
    tags=[(('B',k),z) for k in J for z in zs]+[(('E',K),z) for K in (2,5,6,9,10,13,14) for z in (('B',1),('B',5))]
    bad_ex=[]
    for t in tags:
        k=(t[0][1])%8
        Pk=ng2.pre3(target_of,t)
        bad=ng2.minimize3(ng2.product3(J[k],Pk,lambda a,b:a and not b))
        if bad.F: bad_ex.append((t,ng2.shortest(bad)))
    return bad_ex
PN=3
if __name__=="__main__":
    R=int(sys.argv[1]); C=int(sys.argv[2])

    PN=int(sys.argv[5]) if len(sys.argv)>5 else 3
    S,words=collect(R,C,int(sys.argv[4]) if len(sys.argv)>4 else 6,int(sys.argv[3]))
    J={k:jdfa(S[k],R,C,PFX[k]) for k in S}
    print("R",R,"C",C,"sigs",{k:len(S[k]) for k in S},"states",{k:len(J[k].d) for k in J},
          "real acc",{k:(sum(J[k].acc(list(w)) for w in words[k]),len(words[k])) for k in J},flush=True)
    be=check(J)
    print("CLOSED" if not be else "not closed: "+str(be[:6]),flush=True)
    pickle.dump((S,R,C),open(f'/tmp/inv/cl/learn_R{R}_C{C}.pkl','wb'))
