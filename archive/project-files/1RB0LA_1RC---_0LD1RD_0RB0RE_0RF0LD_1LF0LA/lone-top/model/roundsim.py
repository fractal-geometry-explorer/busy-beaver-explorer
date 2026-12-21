# digit-level climb simulator built on model.py; right side as tokens
import sys
exec(open('/home/user/work/model/model.py').read())
INF=10**30
M6=(1,1,1,1,1,1); ODD=(0,1,1,1,1,1,1,0,0,0,0); TREST=(1,1,1,0,1,1,1,1,1,1,1,0,0,0,0,0,0)
def climb(ws,d0,toks,maxev=10**6,log=None):
    """toks: list of ('Z',k) / ('M',) / ('T',). returns final state and event log"""
    ws=list(ws); toks=[list(t) for t in toks]; ev=0; det=0
    def headtok():
        while toks and toks[0][0]=='Z' and toks[0][1]==0: toks.pop(0)
        return toks[0] if toks else ['Z',INF]
    while ev<maxev:
        ev+=1
        t=headtok()
        if t[0]=='M':
            if log is not None: log.append(('preabs',tuple(ws),d0))
            r=low_rule(d0,M6); assert r[0]=='done',('abs',d0,r)
            ds=r[1]; ws=ws+list(reversed(ds[1:])); d0=ds[0]; toks.pop(0)
            if log is not None: log.append(('abs',tuple(ws),d0))
            continue
        if t[0]=='T':
            r=low_rule(d0,M6); assert r[0]=='done'
            ds=r[1]; ws=ws+list(reversed(ds[1:])); d0=ds[0]; toks.pop(0)
            # tail rest needs 1^3 0 1^7 0^6
            nt=headtok()
            assert nt[0]=='Z' and nt[1]>=6, ('tail gap',nt)
            nt[1]-=6
            st={'restarts':0,'passes':1}
            res=event(ws,d0,TREST)
            ws,d0=res[1],res[2]
            if log is not None: log.append(('tail',tuple(ws),d0))
            continue
        # zeros
        k=t[1]
        nxt=toks[1] if len(toks)>1 else None
        if k>=2:
            res=event(ws,d0,(0,0)); ws,d0=res[1],res[2]; t[1]-=2
            if res[3].get('detach'): det+=res[3]['detach']; 
            if log is not None and res[3].get('detach'): log.append(('detach',tuple(ws),d0))
            continue
        # k==1
        if nxt is not None and nxt[0]=='M':
            after=toks[2] if len(toks)>2 else ['Z',INF]
            assert after[0]=='Z' and after[1]>=4, ('odd needs 0^4',after)
            res=event(ws,d0,ODD,marker=True); ws,d0=res[1],res[2]
            toks.pop(0); after[1]-=4   # marker stays (moved right by 4)
            if log is not None: log.append(('odd',tuple(ws),d0))
            continue
        raise Flag(('unhandled odd before',nxt))
    return ws,d0,toks
