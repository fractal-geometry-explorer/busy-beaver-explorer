import json,subprocess,os,sys,itertools
from multiprocessing import Pool
d=json.load(open('/mnt/project-files/benchmark/decided.json'))['machines']
items=[x for x in d if x['verdict']=='nonhalting' and x['method'] in ('N2','N4','N3')]
OUT=sys.argv[1]; NODES=sys.argv[2] if len(sys.argv)>2 else '40000'
P=[(1,2,2),(2,1,2),(1,3,2),(2,2,2)]
jobs=[(x['machine'],mir,dd,p) for x in items for mir in (0,1) for dd in (0,1) for p in P]
def f(j):
    m,mir,dd,(kd,md,ks)=j
    try: o=subprocess.run(['/home/user/blk/blkfar2',m,str(mir),str(dd),str(kd),str(md),str(ks),'6','300000',NODES],capture_output=True,text=True,timeout=900).stdout.strip()
    except subprocess.TimeoutExpired: o='TIMEOUT'
    return {'j':j,'o':o}
done=set()
if os.path.exists(OUT): done={tuple(json.dumps(json.loads(l)['j'])) for l in open(OUT)}
jobs=[j for j in jobs if tuple(json.dumps(list(j[:3])+[list(j[3])])) not in done]
print(len(jobs),flush=True)
with Pool(4) as p, open(OUT,'a') as fo:
    for r in p.imap_unordered(f,jobs):
        fo.write(json.dumps(r)+'\n'); fo.flush()
        if r['o'].startswith('CLOSED'): print(r,flush=True)
