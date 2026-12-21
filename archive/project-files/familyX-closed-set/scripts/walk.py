import sys, random; sys.setrecursionlimit(1000000)
T={'D':'1100','o':'0110','i':'0010'}
WB={'010':'010','000':'000','011':'011','001':'001','110':'110'}
def incNil(m):
    out=''
    while m>0:
        m-=1; out+= 'i' if m%2 else 'o'; m//=2
    return out
DEPTH=[0]
def vis(m,E,w,d=0):
    DEPTH[0]=max(DEPTH[0],d)
    if m==0: return E,w
    if E=='':
        if w is None: return incNil(m),None
        g,R=w; x=wstep(g,R,d+1); return vis(m-1,x[0],x[1],d+1)
    t=E[0]
    if t=='D': e,w2=vis(2*m,E[1:],w,d+1); return 'D'+e,w2
    if t=='o': e,w2=vis(m//2,E[1:],w,d+1); return ('i' if m%2 else 'o')+e,w2
    e,w2=vis((m+1)//2,E[1:],w,d+1); return ('o' if m%2 else 'i')+e,w2
def wstep(g,R,d):
    if g=='010': return '',('000',R)
    if g=='000': return '',('011',R)
    if g=='011': return '',('001',R)
    if g=='110': return uvis(R,d+1)
    # 001
    if R=='': return 'oo',None
    t=R[0]
    if t=='D':
        e,w=vis(1,R[1:],None,d+1); assert w is None; return 'o',('110',e)
    if t=='o': e,w=uvis(R[1:],d+1); return 'o'+e,w
    return 'o',('000',R[1:])
def uvis(R,d):
    DEPTH[0]=max(DEPTH[0],d)
    if R=='': return 'Di',None
    t=R[0]
    if t=='D':
        e,w=vis(1,R[1:],None,d+1); assert w is None; e2,w2=uvis(e,d+1); return 'D'+e2,w2
    if t=='o':
        e,w=uvis(R[1:],d+1); e2,w2=vis(1,e,w,d+1); return 'D'+e2,w2
    return 'D',('011',R[1:])
def inc(n,w): return vis(n,w,None)[0]
Pre='oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDo'
def epoch(w):
    x=inc(2047,w); assert x[0]=='i'
    E,ww=vis(253952,'',('011',x[1:]))
    return E,ww
if __name__=='__main__':
    sys.path.insert(0,'.')
    import multiep
    def tokw(s):
        s=s+'0'*((-len(s))%4); inv={v:k for k,v in T.items()}
        return ''.join(inv.get(s[k:k+4],'?') for k in range(0,len(s),4))
    w12='oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDoDoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiiioooiiiiiiiiiioiii'
    E,ww=epoch(w12); print(ww, DEPTH[0])
    ref=tokw(multiep.op(''.join(T[c] for c in w12)))
    print(E.rstrip('o')==ref.rstrip('o'), E[-20:], ref[-20:])
