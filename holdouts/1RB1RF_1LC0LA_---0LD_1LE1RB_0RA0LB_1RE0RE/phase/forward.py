"""One phase on a list [(k_i,b_i)] (interior blocks), tail opaque. Returns (new ks, None) or event index."""
def forward(bl):
    """bl: [(k,b),...]; returns lists c, gain, eout, mode for every block"""
    k1,b1=bl[0];j,r=divmod(k1,3)
    mode='D' if r==0 else 'H'; e=0 if r==0 else r-1
    gain=[4*j+(r>0)];c=[None]
    ms=[(mode,e)]
    add=[0]
    for i in range(1,len(bl)):
        b=bl[i-1][1]
        if b%2: bonus=(b-5)//2
        elif mode=='D': mode='H';e=0;bonus=(b-6)//2
        else: mode='D';gain[-1]+=e;e=0;bonus=(b-4)//2
        k=bl[i][0]
        ms.append((mode,e))
        if mode=='D': ci=k;g=2*ci
        else: ci=(k+e)//2;e=(k+e)%2;g=3*ci
        c.append(ci);gain.append(g+bonus)
    return c,gain,ms,(mode,e)
def law(bl):
    c,g,ms,_=forward(bl)
    out=[]
    for i in range(len(bl)-1):
        v=g[i]-c[i+1]
        if v<0: return ('event',i,v,out)
        out.append(v)
    return ('ok',out)
