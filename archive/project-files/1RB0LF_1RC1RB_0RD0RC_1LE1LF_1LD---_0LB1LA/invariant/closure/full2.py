import sys
sys.path.insert(0,'/tmp/inv/cl')
import ng2, gfp
from ng2 import D3
ng2.DIRECTZERO=True; gfp.BIGONLY=False
def jdfa(R, emin, extra, r=2):
    """no lone 1; trailing zeros e: (e>=emin and e%4 in R) or (e in extra and the last one-run is exactly 1^2)"""
    idx={}; st=[]; delta=[]
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('X'); acc=get('A'); s0=get(('Z',0))
    i=0
    while i<len(st):
        s=st[i]
        if s in ('X','A'): delta[i]=[dead]*3; i+=1; continue
        if s[0]=='Z':
            n=s[1]; okz = n>=emin and (n%4) in R; okx = n in extra
            nn = n+1 if n<emin+8 else n+1-4
            to1 = get(('O',1,'any')) if okz else (get(('O',1,'exact2')) if okx else dead)
            row=[get(('Z',nn)), to1, dead]
        elif s[0]=='O':
            c,cond=s[1],s[2]
            okc = c>=2 and (cond=='any' or c==2)
            nxt = get(('O',min(c+1,4),cond))
            row=[get(('M',)) if okc else dead, nxt, acc if okc else dead]
        else:
            row=[get(('M',)), get(('O',1,'any')), acc]
        delta[i]=row; i+=1
    return ng2.minimize3(D3(delta,{acc},s0))
def run(J,label):
    def target_of(t):
        Ka,Za=t
        if Za[1]%4!=1: return None
        if Ka[0]=='E':
            K=Ka[1]
            if K<2 or K%4 not in (1,2): return None
            return J[K%4]
        return J[Ka[1]] if Ka[1] in (1,2) else None
    tags=[(('B',k),z) for k in (1,2) for z in [('E',1),('E',5),('E',9),('B',1)]]+[(('E',K),('B',1)) for K in (2,5,6,9,10)]
    ok=True
    for t in tags:
        k=t[0][1]%4
        Pk=ng2.pre3(target_of,t)
        bad=ng2.minimize3(ng2.product3(J[k],Pk,lambda a,b:a and not b))
        ex=ng2.shortest(bad) if bad.F else None
        if ex is not None: ok=False; print(label,t,"NOT closed e.g. "+ex,flush=True)
    print(label,"ALL CLOSED" if ok else "not closed",flush=True)
    return ok
if __name__=="__main__":
    J={1:jdfa({2,3},2,{1}),2:jdfa({3,0},3,{2})}
    run(J,"exact2-extra")
