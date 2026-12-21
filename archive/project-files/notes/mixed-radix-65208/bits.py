import sys
# stacks as lists, top = end. blank = 0 beyond.
def run(maxsteps):
    L=[1]; R=[]; d='>'; steps=1; n=0
    def pk(S,i): return S[-1-i] if i<len(S) else 0
    def pop(S,k):
        for _ in range(k):
            if S: S.pop()
    def push(S,bits):  # bits given closest-first
        for b in reversed(bits): S.append(b)
    hist={}
    while steps<maxsteps:
        n+=1
        if d=='>':
            a,b,c,e=(pk(R,i) for i in range(4))
            if a==1: pop(R,1); push(L,[0]); steps+=1
            elif b==0: s=9 if c else 5; pop(R,2); push(R,[0,1,1]) if False else None; \
                 pop(R,1); push(R,[0,1,1]); d='<'; steps+=s
            elif c==0: return ('HALT',steps+2,n)
            elif e==0: pop(R,4); push(L,[0,1,1,0]); steps+=6
            else: pop(R,4); push(R,[0,0,0,0]); d='<'; steps+=7
        else:
            a,b,c,e=(pk(L,i) for i in range(4))
            if a==0 and b==0: pop(L,2); push(L,[0,1]); d='>'; steps+=3
            elif a==0 and c==0: pop(L,3); push(R,[0,1,1]); steps+=3
            elif a==0 and e==0: pop(L,4); push(R,[0,1,1,1]); steps+=12
            elif a==0:
                r=pk(R,0); pop(L,4); pop(R,1)
                if r==0: push(L,[1,1,0,0]); push(R,[1]); d='>'
                else: push(L,[1,0,0]); push(R,[0,0])
                steps+=9
            elif b==0: pop(L,2); push(R,[0,0]); steps+=2
            elif c==0: pop(L,3); push(R,[0,1,1]); steps+=7
            else:
                r=pk(R,0); pop(L,3); pop(R,1); push(L,[0]); push(R,[0,1,1]); steps+=8 if r==0 else 12
    return ('running',steps,n,L,R)
