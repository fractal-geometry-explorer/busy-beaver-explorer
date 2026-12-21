# Window-indexed product abstraction: key=(d, exact top-k of L, exact top-k of R) -> (lang L rest, lang R rest)
import sys; sys.path.insert(0,'/tmp/pa')
from prod import *
K=int(sys.argv[1]); MAXIT=int(sys.argv[2]); M=int(sys.argv[3])
def widen(d):
    d=minimize(d); Q=range(len(d.t))
    part={q:(1 if q in d.f else 0) for q in Q}
    for _ in range(M):
        sig={q:(part[q],part[d.t[q][0]],part[d.t[q][1]]) for q in Q}; ids={}
        part={q:ids.setdefault(sig[q],len(ids)) for q in Q}
    n=len(set(part.values())); t=[[None,None] for _ in range(n)]; f=set()
    # NFA quotient -> determinize via subset construction
    nt={}
    for q in Q:
        for c in (0,1): nt.setdefault((part[q],c),set()).add(part[d.t[q][c]])
        if q in d.f: f.add(part[q])
    start=frozenset([part[d.start]]); idx={start:0}; T=[None]; F=set(); st=[start]
    while st:
        S=st.pop(); e=[]
        for c in (0,1):
            R=frozenset(r for p in S for r in nt.get((p,c),()))
            if R not in idx: idx[R]=len(T); T.append(None); st.append(R)
            e.append(idx[R])
        T[idx[S]]=tuple(e)
        if S & f: F.add(idx[S])
    return minimize(DFA(T,F,0))
EMPTY=DFA([(0,0)],set())
def splitw(w,lang,k):
    # extend window w to length k using lang; yield (w',lang')
    if len(w)>=k:
        yield w[:k], prepend(lang,w[k:]) if len(w)>k else lang; return
    for c in '01':
        l2=quot(lang,c)
        if not empty(l2): yield from splitw(w+c,l2,k)
def main():
    S={}   # key -> [LA, LB]
    def add(key,la,lb):
        if key in S:
            o=S[key]; ua=widen(union(o[0],la)); ub=widen(union(o[1],lb))
            ch = not same(ua,o[0]) or not same(ub,o[1])
            if ch: S[key]=[ua,ub]
            return ch
        S[key]=[widen(la),widen(lb)]; return True
    z=zeros()
    add(('>','1'+'0'*(K-1),'0'*K),z,z)
    work=set(S)
    it=0
    while work and it<MAXIT:
        it+=1
        key=work.pop(); d,wl,wr=key; la,lb=S[key]
        for dd,pL,pR,d2,qL,qR in RULES:
            if dd!=d or not wl.startswith(pL) or not wr.startswith(pR): continue
            if d2=='>' and False: pass
            nl=qL+wl[len(pL):]; nr=qR+wr[len(pR):]
            # halting check happens via key with d='>' and wr startswith 010
            for wl2,la2 in splitw(nl,la,K):
                for wr2,lb2 in splitw(nr,lb,K):
                    k2=(d2,wl2,wr2)
                    if add(k2,la2,lb2): work.add(k2)
            break
        else:
            if d=='>' and wr.startswith('010'):
                print('ABSTRACT HALT at key',key,'states',len(S),'it',it); return
            raise Exception('no rule '+str(key))
        if it%2000==0: print(it,len(S),len(work),max(len(v[0].t)+len(v[1].t) for v in S.values()),flush=True)
    print('CLOSED' if not work else 'LIMIT', it, len(S), max(len(v[0].t)+len(v[1].t) for v in S.values()))
main()
