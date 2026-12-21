"""Concrete successors under the abstraction: for tag t and word w, every (successor tag set, successor word) that
gfp.pre's NFA can produce (same tiles, same modes). Mirrors gfpc24.pre."""
import sys
sys.path.insert(0,'/tmp/inv/cl')
import gfpc24 as gfp
from fix import tiles
def posts(tag,w,leadz=6):
    Ka,Za=tag[0],tag[1]; Kc,Zc=gfp.conc(Ka),gfp.conc(Za)
    inp=list(reversed(w))+[0]*leadz
    res=set()
    for cs,sc,K2,Z2 in gfp.right(Kc,Zc):
        if sc and sc[-1]==0:
            ss=gfp.succ(tag,K2,Z2,0)
            if ss is None: continue
            starts=[(cs,('T',ss),tuple(reversed(sc)))]
        else:
            starts=[(cs,('O',K2,Z2,0),())]
        frontier=set(starts)
        for a in inp:
            nf=set()
            for cs2,mode,out in frontier:
                opts=[(a,'DONE')] if cs2=='DONE' else [(a2,'DONE' if lcs==() else lcs) for (a2,lcs,h) in tiles(a,cs2) if not h]
                for a2,ncs in opts:
                    if mode[0]=='T': nf.add((ncs,mode,out+(a2,)))
                    else:
                        _,k2,z2,j=mode
                        if a2==1:
                            j2=('big',(j[1]+1)%gfp.MOD) if isinstance(j,tuple) else (j+1 if j+1<gfp.JCAP else ('big',(j+1)%gfp.MOD))
                            nf.add((ncs,('O',k2,z2,j2),out))
                        else:
                            ss=gfp.succ(tag,k2,z2,j)
                            if ss is None: continue
                            nf.add((ncs,('T',ss),out+(0,)))
            frontier=nf
            if len(frontier)>200000: raise RuntimeError("blowup")
        for cs2,mode,out in frontier:
            if cs2!='DONE': continue
            if mode[0]=='T':
                wr=list(reversed(out))
                while wr and wr[0]==0: wr.pop(0)
                res.add((mode[1],bytes(wr)))
            else:
                ss=gfp.succ(tag,mode[1],mode[2],mode[3])
                if ss is not None: res.add((ss,b''))
    return res
