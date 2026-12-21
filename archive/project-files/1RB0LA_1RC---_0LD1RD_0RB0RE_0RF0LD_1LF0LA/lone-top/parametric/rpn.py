import itertools,sys
sys.setrecursionlimit(10000)
STD=['m','0','1','2']
THRU={('0','3'):('1','m'),('2','3'):('3','m'),('0','F4'):('1','0'),('2','F4'):('3','0'),('0','P2'):('P0','2'),('2','P2'):('P2','2'),
 ('m','PM'):('PM','2'),('0','PM'):('m','2'),('1','PM'):('P0','2'),('2','PM'):('1','2'),('3','PM'):('P2','2')}
RST={('m','3'):('0','m'),('1','3'):('2','m'),('PM','3'):('m','m'),('P0','3'):('1','m'),('P2','3'):('3','m'),
 ('m','P2'):('0','PM'),('1','P2'):('2','PM'),('3','P2'):('F4','PM'),('m','F4'):('0','0'),('1','F4'):('2','0'),('3','F4'):('F4','0')}
for d in 'm0123': RST[(d,'P0')]=(d,'0')
class Stuck(Exception): pass
def rpn(rout,ds,depth=0):
    """rout nearest-first list (reversed output so far), ds list. returns final rout"""
    rout=list(rout); ds=list(ds)
    while ds:
        c=ds.pop(0)
        if c in STD: rout.insert(0,c); continue
        if not rout: raise Stuck(('top',c))
        p=rout[0]
        if (p,c) in THRU:
            p2,c2=THRU[(p,c)]; rout=[c2,p2]+rout[1:]; continue
        if (p,c) in RST:
            e,n=RST[(p,c)]
            if depth>200: raise Stuck('deep')
            rout=rpn([], list(reversed([e]+rout[1:])), depth+1)
            ds.insert(0,n); continue
        raise Stuck((p,c))
    return rout
V={'m':-1,'0':0,'1':1,'2':2,'3':3,'P0':0,'P2':2,'PM':-2,'F4':4}
def val(w):
    v=0
    for d in w: v=4*v+V[d]
    return v
