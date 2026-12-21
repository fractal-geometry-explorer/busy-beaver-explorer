from driver import *
def cands(r):
    out=[]
    for p in DIG:
        r1=remove_one(Q0[p],r)
        if r1 is not None:
            n=count_W(r1)
            out.append((p,n,remove_exact(W,n,r1) if n else r1))
    return out
c=CFGS[0]
for k in range(3):
  for cmd in CHUNKS[k]:
    if cmd[0]=='b':
        zl,zr,_,_=qk('R',c)
        kk=count_W(zr); r=remove_exact(W,kk,zr) if kk else zr
        dm=[x for seg in cmd[2][0] for x in seg[1]]
        # walk DM's parse, and list cands at each pos
        line=[]
        for p,n in dm:
            cs=cands(r)
            line.append('%s/%d:{%s}'%(p,n,','.join('%s/%d'%(a,b) for a,b,_ in cs)))
            r=remove_exact(W,n,remove_one(Q0[p],r)) if n else remove_one(Q0[p],r)
        print(' '.join(line)[:300])
    c=exec_cmd(cmd,c)
