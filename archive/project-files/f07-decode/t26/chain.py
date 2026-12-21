import sys, collections
sys.path.insert(0,'/tmp/t26')
from explore import step
BIG=200
def split(segs): return [i for i,(x,p) in enumerate(segs) if x>=BIG and p<40]
best=[]
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for c in range(lo,hi):
    y,r=10,[(2,2),(0,c)]
    shapes=[(y,tuple(r[0]))]
    while True:
        out=step(y,r,X=1000002)
        if out=='HALT': print('HALT',c,shapes); break
        segs=out[2:]; idx=split(segs)
        if len(idx)>1 or not idx:
            shapes.append(('push', segs[idx[0]] if idx else None, segs[idx[0]+1] if idx else None)); break
        i=idx[-1]; y,r=segs[i][1],segs[i+1:]
        shapes.append((y,r[0],tuple(x for x,p in r[1:])))
    if len(shapes)>=8: print(c,len(shapes),shapes); sys.stdout.flush()
