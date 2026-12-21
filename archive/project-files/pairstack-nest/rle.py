import sys
def parse(tm):
    T={}
    for i,p in enumerate(tm.split('_')):
        for s in range(2):
            t=p[3*s:3*s+3]
            T[(i,s)] = None if t[2] in '-Z' or t=='---' else (int(t[0]), 1 if t[1]=='R' else -1, ord(t[2])-65)
    return T
class Sim:
    # left: list of [sym,count], top = end (nearest head). right similarly. head reads cur symbol cell (separate).
    def __init__(s,tm):
        s.T=parse(tm); s.L=[]; s.R=[]; s.q=0; s.steps=0; s.pos=0
    def read(s,stack):
        if not stack: return 0
        return stack[-1][0]
    def pop(s,stack):
        if not stack: return 0
        stack[-1][1]-=1
        v=stack[-1][0]
        if stack[-1][1]==0: stack.pop()
        return v
    def push(s,stack,sym,n=1):
        if n<=0: return
        if stack and stack[-1][0]==sym: stack[-1][1]+=n
        elif not stack and sym==0: pass
        else: stack.append([sym,n])
    def step(s):
        # head symbol: top of R is the cell under head
        sym = s.read(s.R)
        tr=s.T[(s.q,sym)]
        if tr is None: return False
        w,d,nq=tr
        if d==1: fwd,bwd=s.R,s.L
        else: fwd,bwd=s.L,s.R
        if nq==s.q and d==1:
            # chain: run of sym under head in R
            n = s.R[-1][1] if s.R else None
            if n is None: # blank infinite to right, moving right in same state reading 0 -> infinite loop
                return 'inf'
            s.R.pop(); s.push(s.L,w,n); s.steps+=n; s.pos+=n; return True
        if nq==s.q and d==-1:
            # head on cell = top of R, run of sym continues into L
            n=1
            if s.R: 
                s.R[-1][1]-=1
                if s.R[-1][1]==0: s.R.pop()
            if s.L and s.L[-1][0]==sym:
                n+=s.L[-1][1]; s.L.pop()
            elif not s.L and sym==0: return 'inf'
            s.push(s.R,w,n); v=s.pop(s.L); s.push(s.R,v,1); s.steps+=n; s.pos-=n
            return True
        # normal single step
        if s.R:
            s.R[-1][1]-=1
            if s.R[-1][1]==0: s.R.pop()
        if d==1:
            s.push(s.L,w,1); s.pos+=1
        else:
            s.push(s.R,w,1)
            v=s.pop(s.L); s.push(s.R,v,1); s.pos-=1
        s.q=nq; s.steps+=1
        return True
def fmt(stack,rev):
    it = stack if not rev else stack[::-1]
    return ' '.join(f"{a}" if b==1 else f"{a}^{b}" for a,b in it)
