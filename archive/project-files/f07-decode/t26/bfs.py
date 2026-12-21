import sys, collections, random, json
sys.path.insert(0,'/tmp/t26')
import explore
from explore import step
BIG=200
def typ(y,rest): return (y,tuple((x, p if p<BIG else None) for x,p in rest))
def params(rest): return tuple(p for x,p in rest if p>=BIG)
def split(segs):
    # segs: tokens after prefix. segment tokens: x>=BIG and p<40
    idx=[i for i,(x,p) in enumerate(segs) if x>=BIG and p<40]
    return idx
pool=collections.defaultdict(list)
trans=collections.defaultdict(list)
K0=range(int(sys.argv[1]),int(sys.argv[2]))
frontier=[(8,[(0,3),(0,2*k+6),(0,0),(0,k)]) for k in K0]
for y,r in frontier: pool[typ(y,r)].append((y,r))
for level in range(int(sys.argv[3])):
    nf=[]
    for y,r in frontier:
        out=step(y,r,X=100002)
        if out=='HALT': print('HALT from',y,r); continue
        if out is None or out[0]=='RAW': print('odd',y,r,out); continue
        segs=out[2:]
        idx=split(segs)
        if not idx: print('noseg',y,r,segs); continue
        i=idx[-1]; y2=segs[i][1]; r2=segs[i+1:]
        pushed=len(idx)>1
        trans[typ(y,r)].append((params(r),typ(y2,r2),params(r2),pushed, segs[i][0] if pushed else None))
        if len(pool[typ(y2,r2)])<60:
            pool[typ(y2,r2)].append((y2,r2)); nf.append((y2,r2))
    frontier=nf
    print('level',level,'frontier',len(frontier),'types',len(pool)); sys.stdout.flush()
for t,L in sorted(trans.items(),key=lambda kv:(kv[0][0],str(kv[0][1]))):
    outs=collections.Counter((o,p) for _,o,_,p,_ in L)
    print(t,'->',dict(outs))
json.dump([(repr(k),v) for k,v in trans.items()],open('/tmp/t26/trans.json','w'))
