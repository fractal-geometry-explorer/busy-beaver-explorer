def tlz(ks):
    out=[]
    for k in ks: out+=[0]*(2*k)+[1]
    return out
def step(r,w):
    """one inner sweep (core + left-end events of MacroRun.next), without the appended digit. returns (r,w,event)"""
    ev=[i for i,x in enumerate(w) if x%2==0]
    if not ev:
        ks=[x//2 for x in w]
        if r%2==0: return None
        if r==3:
            if not ks: return None
            return 3,[0]*(2*ks[0]+2)+[1]+tlz(ks[1:]),'carry3'   # stepD(rep(2k+2)0) 0 ks' = zeros ++ [1] ++ tl ks'
        if r%6==3: return 3,[0]*(2*((r-9)//6)+3)+[1]+tlz(ks),'carry9'
        return None
    p=ev[-1]; b=w[p]; ks=[x//2 for x in w[p+1:]]
    if p==0:
        if b==0:
            if not ks: return r+6,[],'raw0'
            return r+6,[0]*(2*ks[0])+[1]+tlz(ks[1:]),'raw0'
        i=b//2-1
        return r+3,[0]*(2*i+1)+[1]+tlz(ks),'raweven'
    a=w[p-1]
    if b==0: return r,w[:p-1]+[a+2]+tlz(ks),'core'
    i=b//2-1
    return r,w[:p-1]+[a+1]+[0]*(2*i+1)+[1]+tlz(ks),'core'
def run(r,w,T,app=lambda t:[1]):
    res=[]
    for t in range(1,T+1):
        s=step(r,w)
        if s is None: res.append((t,'STOP',r)); break
        r,w,e=s; w=w+app(t)
        if all(x%2 for x in w): res.append((t,r,len(w)))
    return res
if __name__=="__main__":
    import sys
    for z in (1,3,5,7):
        print(z,run(3,[0]*z,400))
