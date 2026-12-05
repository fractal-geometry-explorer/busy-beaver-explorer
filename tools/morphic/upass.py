# upass.py [OUT.json] : uniform-recurrence profile (rec.uprof) of the last snapshot of every stored candidate, best group first
import gzip,glob,json,collections,rec,os,sys
import os
SNAPS=os.environ.get('MORPH_SNAPS','/tmp/morph/snaps')  # gzipped msnap output of candidate machines
out=[]
for f in glob.glob(os.path.join(SNAPS,'*.txt.gz')):
    m=os.path.basename(f)[:-7]
    last={}
    for l in gzip.open(f,'rt'):
        x=l.split()
        if len(x)==5: last[x[1]+x[2]]=x[4]
    best=None
    for g,w in last.items():
        u=rec.uprof(w)
        if u[2] is None: continue
        sc=(u[3]-u[2]) if u[3] is not None else 2*(u[2]-u[1])
        if best is None or sc>best[0]: best=(sc,g,len(w),u)
    out.append((best[0] if best else -1,m,best))
out.sort(reverse=True)
json.dump(out,open(sys.argv[1] if len(sys.argv)>1 else 'upass.json','w'))
for x in out[:40]: print(x)
print(collections.Counter(min(x[0],20)//4*4 for x in out))
