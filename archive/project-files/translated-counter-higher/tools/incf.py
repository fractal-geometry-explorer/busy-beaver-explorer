SC={'m':'0','0':'1','1':'2','2':'3','3':'3'}
def topok(tp): return tp in ('T1','T2','L')
def tbok(tp): return tp in ('T1','T2','T3','L')
EXT='EXT'
def rpf(n,tp,rout,ds):
    # rout: list, head = most recently copied digit (rout[0])
    if n==0: return None
    if not ds: return ([],tp,rout)
    d=ds[0]; rest=ds[1:]
    if d!='3': return rpf(n-1,tp,[d]+rout,rest)
    if not rout:
        if tp=='T2': return rpf(n-1,'T3',['m'],rest)
        if tp=='L':
            r=rpf(n-1,'L',[],rest)
            return None if r is None else (r[0]+[EXT],r[1],r[2])
        return None
    dh=rout[0]; r0=rout[1:]
    if dh in '02': return rpf(n-1,tp,['m',SC[dh]]+r0,rest)
    if dh in 'm1':
        if not topok(tp): return None
        a=rpf(n-1,tp,[],list(reversed([SC[dh]]+r0)))
        if a is None: return None
        tx1,tp1,rout2=a
        b=rpf(n-1,tp1,rout2,['m']+rest)
        if b is None: return None
        return (b[0]+tx1+['111'],b[1],b[2])
    return None
def incf(tp,ws,d0,n=10000):
    ws=list(ws)
    if d0 in '02': return ([],tp,ws,SC[d0])
    if not topok(tp): return None
    if d0=='1':
        if not ws: return (['111'],tp,[],'2')
        r=rpf(n,tp,[],ws)
        if r is None or not tbok(r[1]): return None
        return (r[0]+['111'],r[1],list(reversed(r[2])),'2')
    if d0=='3':
        if not ws: return None
        r=rpf(n,tp,[],ws)
        if r is None or not r[2]: return None
        tx,tp1,rr=r; d1=rr[0]; rout=rr[1:]
        if d1 in '02':
            if not tbok(tp1): return None
            return (tx+['111'],tp1,list(reversed(rout))+[SC[d1]],'0')
        if d1 in 'm1':
            if not topok(tp1): return None
            r2=rpf(n,tp1,[],list(reversed([SC[d1]]+rout)))
            if r2 is None or not tbok(r2[1]): return None
            return (r2[0]+['111']+tx+['111'],r2[1],list(reversed(r2[2])),'0')
    return None
