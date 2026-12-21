"""Python copy of bstep (Full.lean astep + XMap.lean xstep) of 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---.
Words are lists, last block first, as in Lean.  A configuration is (W, a, G)."""
def phi(W):
    if len(W)>=2:
        b,x,V=W[0],W[1],W[2:]
        return [1]*((b-1)//2)+[x+2]+V
    return list(W)
def lead2(G):
    t=0
    while t<len(G) and G[t]==2: t+=1
    return t,G[t:]
def ones(s): return [1]*(3*s)
def coll(s,p,g,U):
    if g!=0: return None
    if p==0:
        if U==0: return ([3]+ones(s),1,0)
        if U==1: return ([5]+ones(s),1,1)
        return ([5]+ones(s),U,1)
    if U==0: return ([1,1,1]+ones(s),1,1)
    if U==1: return ([1,1,1]+ones(s),2,1)
    return ([1,1,1]+ones(s),U+1,1)
def bump(W): return [W[0]+2]+W[1:] if W else []
def wshape(W):
    if len(W)<2: return False
    b,x,V=W[0],W[1],W[2:]
    return (b%2==1 and b>=3) or (b==1 and x%2==1 and len(V)>0)
def fresh(x): return [1]*((x-2)//2)+[2]
def astep(W,a,G):
    if len(W)==1:
        x=W[0]
        return (fresh(x),1,[3*(a-1)]+G) if x%2==0 and x>=2 and a>=1 else None
    if len(W)==2 and W[0]==1:
        x=W[1]
        if x%2==0 and x>=2:
            return ([3]+fresh(x),1,[3*(a-2)+1]+G) if a>=2 else None
        return None
    if not wshape(W): return None
    if a>=2: return (phi(phi(W)),1,[3*(a-2)+2]+G)
    if a!=1: return None
    t,R=lead2(G)
    if not R: return (phi(phi(W)),t+2,[])
    h,G0=R[0],R[1:]
    if h>=3: return (phi(phi(W)),t+2,[h-3]+G0)
    U,R2=lead2(G0)
    c=coll(t//2,t%2,h,U)
    if c is None: return None
    C,a2,d=c
    if not R2: return (C+bump(phi(phi(W))),a2,[])
    h2=R2[0]
    if h2>=5: return (C+bump(phi(phi(W))),a2,[h2-5+d]+R2[1:])
    return None
# run-length form
def rl(G):
    S=[]
    for g in reversed(G):
        if S and g==2 and S[0][0]=='two': S[0]=('two',S[0][1]+1)
        elif S and g==5 and S[0][0]=='five': S[0]=('five',S[0][1]+1)
        elif g==2: S.insert(0,('two',1))
        elif g==5: S.insert(0,('five',1))
        elif g>=8 and g%3==2: S.insert(0,('big',(g-8)//3))
        else: S.insert(0,('odd',g))
    return S
def flat(S):
    out=[]
    for k,n in S:
        if k=='two': out+= [2]*n
        elif k=='five': out+=[5]*n
        elif k=='big': out.append(3*n+8)
        else: out.append(n)
    return out
def nextgaps(S,gap_of_big,gap_of_five_lead):
    pass
def xcoll(s,p,g,S):
    # returns (C, a', G', j) following XMap.lean xcoll
    def tail_after(X):  # X: list starting with five/big/[]; returns G' head part for "lose 4" (g=1 or .two cases) 
        pass
    if p==0 and g==0:
        if S and S[0][0]=='five' and S[0][1]>=1: return ([3]+ones(s),1,[0]+[5]*(S[0][1]-1)+flat(S[1:]),2)
        if S and S[0][0]=='big': return ([3]+ones(s),1,[3*S[0][1]+3]+flat(S[1:]),2)
        if not S: return ([3]+ones(s),1,[],2)
        if S[0][0]=='two' and S[0][1]==1:
            R=S[1:]
            if R and R[0][0]=='five' and R[0][1]>=1: return ([5]+ones(s),1,[1]+[5]*(R[0][1]-1)+flat(R[1:]),2)
            if R and R[0][0]=='big': return ([5]+ones(s),1,[3*R[0][1]+4]+flat(R[1:]),2)
            if not R: return ([5]+ones(s),1,[],2)
            return None
        if S[0][0]=='two' and S[0][1]>=2:
            u2=S[0][1]; R=S[1:]
            if R and R[0][0]=='five' and R[0][1]>=1: return ([5]+ones(s),u2,[1]+[5]*(R[0][1]-1)+flat(R[1:]),2)
            if R and R[0][0]=='big': return ([5]+ones(s),u2,[3*R[0][1]+4]+flat(R[1:]),2)
            if not R: return ([5]+ones(s),u2,[],2)
            return None
        return None
    if g==1:
        base=2*s+3+p
        if S and S[0][0]=='five' and S[0][1]>=1: return ([],base,[1]+[5]*(S[0][1]-1)+flat(S[1:]),0)
        if S and S[0][0]=='big': return ([],base,[3*S[0][1]+4]+flat(S[1:]),0)
        if not S: return ([],base,[],0)
        if S[0][0]=='two':
            u=S[0][1]-1; R=S[1:]
            if R and R[0][0]=='five' and R[0][1]>=1: return ([],base+u+1,[1]+[5]*(R[0][1]-1)+flat(R[1:]),0)
            if R and R[0][0]=='big': return ([],base+u+1,[3*R[0][1]+4]+flat(R[1:]),0)
            if not R: return ([],base+u+1,[],0)
        return None
    if p==1 and g==0:
        C=[1,1]+ones(s)+[1]
        if S and S[0][0]=='five' and S[0][1]>=1: return (C,1,[1]+[5]*(S[0][1]-1)+flat(S[1:]),2)
        if S and S[0][0]=='big': return (C,1,[3*S[0][1]+4]+flat(S[1:]),2)
        if not S: return (C,1,[],2)
        if S[0][0]=='two':
            u=S[0][1]-1; R=S[1:]
            if R and R[0][0]=='five' and R[0][1]>=1: return (C,u+2,[1]+[5]*(R[0][1]-1)+flat(R[1:]),2)
            if R and R[0][0]=='big': return (C,u+2,[3*R[0][1]+4]+flat(R[1:]),2)
            if not R: return (C,u+2,[],2)
        return None
    return None
def xanu(c,S):
    W=[3]+[1]*c+[2]
    if S and S[0][0]=='two':
        m0=S[0][1]-1; R=S[1:]
        if R and R[0][0]=='five' and R[0][1]>=1: return (W,m0+3,[1]+[5]*(R[0][1]-1)+flat(R[1:]))
        if R and R[0][0]=='big': return (W,m0+3,[3*R[0][1]+4]+flat(R[1:]))
        if not R: return (W,m0+3,[])
        return None
    if S and S[0][0]=='five' and S[0][1]>=1: return (W,2,[1]+[5]*(S[0][1]-1)+flat(S[1:]))
    if S and S[0][0]=='big': return (W,2,[3*S[0][1]+4]+flat(S[1:]))
    if not S: return (W,2,[])
    return None
def addh(j,W): return [W[0]+j]+W[1:] if W else []
def xstep(W,a,G):
    if len(W)<2: return None
    x,y,V=W[0],W[1],W[2:]
    if x==1 and not V:
        return xanu((y-2)//2,rl(G)) if (y%2==0 and y>=2 and a==1) else None
    if x%2==0 and x>=2 and y>=1 and a>=1:
        return ([1]*((x-2)//2)+[y+2]+V,1,[3*(a-1)]+G)
    if wshape(W) and a==1:
        t,R=lead2(G)
        if not R: return None
        h,G0=R[0],R[1:]
        if h<=1:
            r=xcoll(t//2,t%2,h,rl(G0))
            if r is None: return None
            C,a2,G2,j=r
            return (C+addh(j,phi(phi(W))),a2,G2)
        return None
    return None
def bstep(c):
    W,a,G=c
    r=astep(W,a,G)
    if r is not None: return r
    return xstep(W,a,G)
