import sys,time,functools
sys.path.insert(0,'/tmp/inv/cl')
import rel
from rel import TB

class DFA:
    def __init__(s,delta,F,init=0): s.d=delta; s.F=set(F); s.i=init
    def run(s,q,word):
        for a in word: q=s.d[q][a]
        return q
    def accepts_rev(s,w):  # w left-to-right counter word; DFA reads right-to-left
        return s.run(s.i,list(reversed(w))) in s.F

def normalize(D):
    # eventual acceptance along 0-paths
    n=len(D.d); F=set()
    for q in range(n):
        seen=[];x=q
        while x not in seen: seen.append(x); x=D.d[x][0]
        cyc=seen[seen.index(x):]
        if all(c in D.F for c in cyc): F.add(q)
    return DFA(D.d,F,D.i)

def minimize(D):
    # reachable
    n=len(D.d); reach={D.i}; st=[D.i]
    while st:
        q=st.pop()
        for a in (0,1):
            r=D.d[q][a]
            if r not in reach: reach.add(r); st.append(r)
    rl=sorted(reach)
    part={q:(1 if q in D.F else 0) for q in rl}
    while True:
        sig={q:(part[q],part[D.d[q][0]],part[D.d[q][1]]) for q in rl}
        ids={}; new={}
        for q in rl:
            new[q]=ids.setdefault(sig[q],len(ids))
        if len(ids)==len(set(part.values())): part=new; break
        part=new
    # renumber so init is 0
    order={}; 
    st=[part[D.i]]; order[part[D.i]]=0
    rep={}
    for q in rl: rep.setdefault(part[q],q)
    i=0
    while i<len(st):
        p=st[i]; i+=1
        for a in (0,1):
            r=part[D.d[rep[p]][a]]
            if r not in order: order[r]=len(order); st.append(r)
    delta=[None]*len(order); F=set()
    for p,k in order.items():
        delta[k]=[order[part[D.d[rep[p]][0]]],order[part[D.d[rep[p]][1]]]]
        if rep[p] in D.F: F.add(k)
    return DFA(delta,F,0)

def intersect(A,B):
    idx={(A.i,B.i):0}; st=[(A.i,B.i)]; delta=[]; F=set(); i=0
    while i<len(st):
        a,b=st[i]; row=[]
        for x in (0,1):
            t=(A.d[a][x],B.d[b][x])
            if t not in idx: idx[t]=len(st); st.append(t)
            row.append(idx[t])
        delta.append(row)
        if a in A.F and b in B.F: F.add(i)
        i+=1
    return DFA(delta,F,0)

def equal(A,B):
    idx={(A.i,B.i)}; st=[(A.i,B.i)]
    while st:
        a,b=st.pop()
        if (a in A.F)!=(b in B.F): return False
        for x in (0,1):
            t=(A.d[a][x],B.d[b][x])
            if t not in idx: idx.add(t); st.append(t)
    return True

ALL=DFA([[0,0]],{0})

@functools.lru_cache(maxsize=None)
def tiles(a,cs):
    return tuple(rel.cell_tiles(a,cs))

RS={}
def right(k,z):
    if (k,z) not in RS:
        out=[]
        for cs,tape in rel.right_side(32+k,32+z):
            t=list(tape)
            # final head position = hi = last visited; tape beyond hi blank. find hi: rightmost position the run reached
            # rel.right_side returns tape after run; we recompute Z' as zeros from the end-of-run cell.
            out.append((cs,t))
        RS[k,z]=out
    return RS[k,z]

def parse(tape_and_hi):
    t,hi=tape_and_hi
    q=hi; Z=0
    while q>=0 and t[q]==0: Z+=1; q-=1
    K=0
    while q>=0 and t[q]==1: K+=1; q-=1
    return t[:q+1],K,Z

def pre(S, k, z, kmin=4):
    """DFA of counter words w (tag k,z) whose sweep has no halt and lands in S[tag']."""
    starts=[]
    for cs,(t,hi) in right_full(k,z):
        sc,K2,Z2=parse((t,hi))
        if K2<kmin: continue
        if any(x==0 for x in sc) or True:
            pass
        if 0 in sc:
            tag=(K2%4,Z2%4)
            if tag not in S: continue
            D=S[tag]
            starts.append((cs,('T',tag),D.run(D.i,list(reversed(sc)))))
        else:
            # sc is all ones (or empty): its ones and the trailing ones of the transduced word join the block
            starts.append((cs,('ONES',(K2+len(sc))%4,Z2%4),None))
    def adv(mode,q,a2):
        if mode[0]=='T':
            return mode,S[mode[1]].d[q][a2]
        _,c,zz=mode
        if a2==1: return ('ONES',(c+1)%4,zz),None
        tag=(c,zz); D=S[tag]
        return ('T',tag),D.d[D.i][0]
    def acc(mode,q):
        if mode[0]=='T': return q in S[mode[1]].F
        D=S[(mode[1],mode[2])]; return D.i in D.F
    init=frozenset(starts)
    idx={init:0}; st=[init]; delta=[]; F=set(); i=0
    while i<len(st):
        X=st[i]; row=[]
        for a in (0,1):
            Y=set()
            for cs,mode,q in X:
                if cs=='DONE':
                    m2,q2=adv(mode,q,a); Y.add(('DONE',m2,q2)); continue
                for (a2,lcs,h) in tiles(a,cs):
                    if h: continue
                    m2,q2=adv(mode,q,a2)
                    Y.add(('DONE' if lcs==() else lcs, m2, q2))
            Y=frozenset(Y)
            if Y not in idx: idx[Y]=len(st); st.append(Y)
            row.append(idx[Y])
        delta.append(row)
        if any(cs=='DONE' and acc(mode,q) for cs,mode,q in X): F.add(i)
        i+=1
        if i>300000: raise RuntimeError("too big")
    return normalize(minimize(DFA(delta,F,0)))

RF={}
def right_full(k,z):
    if (k,z) in RF: return RF[k,z]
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
                out.append((cs,(tape,p))); return
            e=TB[s,r]
            if e is None: return
            tape[p]=e[0]; p+=e[1]; s=e[2]; steps+=1; started=True
            if p>hi: hi=p
            if p>=len(tape)-1: tape.append(0)
            if steps>10**6: return
    K0,Z0=32+k,32+z
    tape=[1]*K0+[0]*Z0+[0]*16
    go(tape,K0+Z0-1,2,K0+Z0-1,(),False)
    RF[k,z]=out
    return out

if __name__=="__main__":
    tags=[(k,z) for k in range(4) for z in range(4)]
    S={t:ALL for t in tags}
    for it in range(60):
        t0=time.time(); S2={}
        for t in tags:
            P=pre(S,*t)
            S2[t]=minimize(normalize(minimize(intersect(S[t],P))))
            S2[t]=normalize(S2[t])
        same=all(equal(S[t],S2[t]) for t in tags)
        print("iter",it,{t:len(S2[t].d) for t in tags if len(S2[t].d)>1 or S2[t].F}, "time",round(time.time()-t0,1),flush=True)
        S=S2
        if same: print("FIXED POINT"); break
    import pickle; pickle.dump({t:(S[t].d,S[t].F,S[t].i) for t in tags},open('/tmp/inv/cl/S.pkl','wb'))
