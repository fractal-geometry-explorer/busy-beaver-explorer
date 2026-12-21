"""cfa with memory: the counter side is C (concrete cells, <= K) + S (up to J known letters) + any word over LAM.
Visits act on S exactly (rules applied letter by letter) and on the unknown rest abstractly (any LAM word stays one).
Reading past S branches over LAM. Sound over-approximation: if the reachable set is closed with no halt, no halt."""
import sys
from collections import deque
from visit_screen import parse
from lazy5 import visit_calls
from cfa import absorb

def explore(tm, side, F, B, letters, K=4, KMAX=30, J=6, M=400, warm=10**5, maxstates=3*10**6, trace=False):
    T=parse(tm); inw=-1 if side=='L' else 1; f='ABCDEF'.index(F); b='ABCDEF'.index(B)
    LAM=[tuple(map(int,w)) for w in letters]; RU={}
    for w in LAM:
        r=visit_calls(T,w,f,b,inw,limit=10000); assert r, ('no rule',w)
        assert absorb(r[0],LAM,0)==(), ('not closed',w,r[0])
    def rule(w):
        if w not in RU: RU[w]=visit_calls(T,w,f,b,inw,limit=10000)[:2]
        return RU[w]
    def parse_letters(cells):
        n=len(cells); best={n:()}
        for i in range(n-1,-1,-1):
            for w in LAM:
                j=i+len(w)
                if j<=n and tuple(cells[i:j])==w and j in best: best[i]=(w,)+best[j]; break
        return best.get(0)
    def visitS(S, a=1):
        out=[]
        for w in S:
            if a==0: out.append(w); continue
            cells=w; k=0
            for _ in range(a):
                c2,kk=rule(cells) if cells in LAM else (None,None)
                if c2 is None: return None
                cells=c2; k+=kk
            # result may be a concatenation of letters
            ls=parse_letters(cells)
            if ls is None: return None
            out.extend(ls); a=k
        return tuple(out[:J])        # carry into the unknown rest: abstract
    tape={}; p=0; q=0
    for _ in range(warm):
        tr=T[(q,tape.get(p,0))]
        if tr is None: return dict(result='halted in warm-up')
        tape[p]=tr[0]; p+=tr[1]; q=tr[2]
    lo=min(tape); hi=max(tape)
    left=tuple(tape.get(i,0) for i in range(p-1,lo-1,-1)); right=tuple(tape.get(i,0) for i in range(p+1,hi+1)); h=tape.get(p,0)
    if side=='R': left,right=right,left
    def strip(x):
        x=list(x)
        while x and x[-1]==0: x.pop()
        return tuple(x)
    C=strip(left); O=strip(right)
    for k2 in range(K,len(C)+1):
        c2=absorb(C,LAM,k2)
        if c2 is not None: break
    S=parse_letters(C[len(c2):])[:J]; C=c2
    tow=-1 if side=='L' else 1
    start=(q,h,C,O,S); seen={start}; par={start:None}; dq=deque([start]); halts=[]; fails=[]
    while dq:
        if len(seen)>maxstates: return dict(result='too many states',states=len(seen))
        st=dq.popleft(); q,h,C,O,S=st
        tr=T[(q,h)]
        if tr is None:
            halts.append(st)
            if len(halts)>3: break
            continue
        w,d,q2=tr; succ=[]
        if d==tow:
            if C: succ.append(((q2,C[0],C[1:],(w,)+O,S),''))
            elif q2==f:
                S2=visitS(S)
                if S2 is None: fails.append(('visit',st)); break
                succ.append(((b,w,(),O,S2),'VISIT'))
            elif S: succ.append(((q2,S[0][0],S[0][1:],(w,)+O,S[1:]),'POP'))
            else:
                for L in LAM: succ.append(((q2,L[0],L[1:],(w,)+O,()),'READ '+''.join(map(str,L))))
        else:
            NC=(w,)+C; S2=S
            if len(NC)>K:
                a=absorb(NC,LAM,K)
                if a is None:
                    if len(NC)>KMAX: fails.append(('absorb',st)); break
                else:
                    S2=(parse_letters(NC[len(a):])+S)[:J]; NC=a
            if O: succ.append(((q2,O[0],NC,strip(O[1:]),S2),''))
            else: succ.append(((q2,0,NC,(),S2),''))
        for s,tg in succ:
            if len(s[3])>M: fails.append(('other side too long',)); dq.clear(); break
            if s not in seen: seen.add(s); par[s]=(st,tg); dq.append(s)
    res=dict(states=len(seen),halts=len(halts),fails=[str(x)[:300] for x in fails[:2]])
    res['result']='CLOSED, no halt' if not halts and not fails else ('halt reachable in abstraction' if halts else 'failed')
    if halts and trace:
        path=[]; x=halts[0]
        while par.get(x): pr,tg=par[x]; path.append((tg,x)); x=pr
        res['path']=path[::-1]
    return res

if __name__=='__main__':
    tm,side,F,B,letters=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],sys.argv[5].split(',')
    K,KMAX,J=(int(x) for x in sys.argv[6:9])
    r=explore(tm,side,F,B,letters,K=K,KMAX=KMAX,J=J,trace=True)
    P=r.pop('path',None); print(r)
    if P:
        for tg,(q,h,C,O,S) in P[-25:]:
            print(tg.ljust(12),(' '.join(''.join(map(str,w[::-1])) for w in S[::-1])+' | '+''.join(map(str,C[::-1]))).rjust(60),'ABCDEF'[q],h,''.join(map(str,O)))
