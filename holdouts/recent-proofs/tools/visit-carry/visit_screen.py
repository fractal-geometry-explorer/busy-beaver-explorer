"""Screen BB(6) machines for the recursive 'visit' rules used by busycoq #152-#155.
A visit V of a half-tape X: head on X's first cell in state F, ends one cell outside X in state B,
with X rewritten. For a finite word w followed by an opaque rest X we simulate the machine; whenever the head
enters X in state F we treat it as a nested visit (X := V(X)) returning in state B on w's last cell.
Rules found: w -> (w', k) meaning V(w X) = w' V^k(X)."""
import sys, json, itertools
def parse(tm):
    rows=tm.split('_'); T={}
    for s,row in enumerate(rows):
        for b in (0,1):
            t=row[3*b:3*b+3]
            T[(s,b)]=None if t[2] in '-Z' else (int(t[0]), 1 if t[1]=='R' else -1, ord(t[2])-65)
    return T
def visit(T,w,F,B,inward,limit=400):
    tape=list(w); p=0; s=F; k=0; n=len(w)
    for _ in range(limit):
        if p==n:
            if s!=F: return None
            k+=1; p=n-1; s=B; continue
        if p<0: return (tuple(tape),k) if s==B else None
        tr=T[(s,tape[p])]
        if tr is None: return None
        tape[p]=tr[0]; p+= tr[1]*inward; s=tr[2]
    return None
def screen(tm,L=5):
    T=parse(tm); out=[]
    for F,B,inward in itertools.product(range(6),range(6),(1,-1)):
        rules={}
        for n in range(1,L+1):
            for w in itertools.product((0,1),repeat=n):
                r=visit(T,w,F,B,inward)
                if r: rules[w]=r
        dbl=[w for w,(w2,k) in rules.items() if k==2 and w2==w and len(w)>=2]
        inc=[(w,w2) for w,(w2,k) in rules.items() if k==1 and w2!=w]
        if dbl and inc:
            out.append(dict(F='ABCDEF'[F],B='ABCDEF'[B],side='L' if inward==-1 else 'R',
                            dbl=[''.join(map(str,w)) for w in dbl][:4],
                            inc=[''.join(map(str,a))+'>'+''.join(map(str,b)) for a,b in inc][:6], nrules=len(rules)))
    return out
if __name__=='__main__':
    for tm in sys.stdin.read().split():
        r=screen(tm)
        if r: print(json.dumps({'tm':tm,'hits':r}))
