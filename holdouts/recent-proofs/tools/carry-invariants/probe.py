"""Does a machine's real run behave as an integer-carry word? For a visit system (F,B,side): every time the head
steps into a half-tape in state F a visit starts; it ends when the head steps back out. For the outermost visits
we parse the half-tape into closed letters (exact cover, blank tail allowed if the blank letter is closed) and compare
the machine's result with the carry transducer's prediction for one visit. Reports how many outermost visits return
in state B, how many parse, how many the transducer predicts exactly, and how many visits pass the word's end."""
import sys, json
from carrymap import Carry
def exact_parse(cells,L,maxl):
    n=len(cells); prev=[None]*(n+1); ok=[False]*(n+1); ok[0]=True
    S=set(L)
    for i in range(n):
        if not ok[i]: continue
        for l in range(1,maxl+1):
            if i+l<=n and tuple(cells[i:i+l]) in S and not ok[i+l]: ok[i+l]=True; prev[i+l]=i
    if not ok[n]: return None
    out=[]; j=n
    while j: i=prev[j]; out.append(tuple(cells[i:j])); j=i
    return out[::-1]
def probe(tm,F,B,side,steps=3*10**6,maxw=7):
    z=Carry(tm,F,B,side,maxw); T=z.T; f=ord(F)-65; b=ord(B)-65; inw=1 if side=='R' else -1
    blank=next((c for c in z.L if set(c)=={0}),None)
    maxl=max(map(len,z.L)) if z.L else 1
    tape={}; p=0; s=0; stack=[]; st=dict(top=0,retB=0,parsed=0,exact=0,endpass=0,halt=0)
    def half(q):
        hi=max([k for k,v in tape.items() if v and (k-q)*inw>=0],key=lambda k:(k-q)*inw,default=None)
        if hi is None: return []
        return [tape.get(q+inw*i,0) for i in range(abs(hi-q)+1)]
    pred=None
    for t in range(steps):
        tr=T[(s,tape.get(p,0))]
        if tr is None: st['halt']=t; break
        w,d,ns=tr; tape[p]=w; p+=d; s=ns
        if stack and p==stack[-1][0]-inw:
            q,pr=stack.pop()
            if not stack:
                if s==b: st['retB']+=1
                if pr is not None:
                    got=half(q); want,k=pr
                    want=list(want)
                    while want and want[-1]==0: want.pop()
                    if got==want and s==b: st['exact']+=1
        if s==f and d==inw:
            pr=None
            if not stack:
                st['top']+=1
                cells=half(p)
                if blank:
                    cells=cells+[0]*((-len(cells))%len(blank))
                    cells=cells+list(blank)*4
                L=exact_parse(cells,z.L,maxl) if z.L else None
                if L is not None:
                    st['parsed']+=1
                    o,k=z.run(L,1)
                    if k>0 and not blank: st['endpass']+=1
                    pr=([x for c in o for x in c],k)
            stack.append((p,pr))
    st['pexact']=round(st['exact']/max(1,st['parsed']),3)
    return st
if __name__=='__main__':
    tm,F,B,side=sys.argv[1:5]
    print(json.dumps(dict(tm=tm,sys=F+B+side,**probe(tm,F,B,side,int(sys.argv[5]) if len(sys.argv)>5 else 3*10**6))))
