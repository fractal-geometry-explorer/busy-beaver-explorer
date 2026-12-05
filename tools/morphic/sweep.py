# sweep.py LIST OUT.jsonl : recurrence-complexity profile of record snapshots for every machine
import sys, subprocess, json, gzip, os, collections
import os
SNAPS=os.environ.get('MORPH_SNAPS','/tmp/morph/snaps')  # gzipped msnap output of candidate machines
from multiprocessing import Pool
import rec
MAXS=os.environ.get('MAXS','2000000000'); LMAX=os.environ.get('LMAX','4000')
os.makedirs(SNAPS,exist_ok=True)
def go(m):
    r=subprocess.run(['./msnap',m,MAXS,LMAX],capture_output=True,text=True,timeout=1200)
    lines=r.stdout.split('\n'); end=lines[-2] if len(lines)>1 else ''
    groups=collections.defaultdict(list)
    for l in lines:
        f=l.split()
        if len(f)==5: groups[f[1]+f[2]].append((int(f[0]),f[4]))
    res={'m':m,'end':end,'groups':{}}
    best=0
    for g,L in groups.items():
        w=L[-1][1]
        p=rec.profile(w) if len(w)>=64 else None
        res['groups'][g]={'n':len(L),'len':len(w),'step':L[-1][0],'prof':p}
        if p: best=max(best,p[3]-p[1])
    res['score']=best
    if best>=24:
        with gzip.open(os.path.join(SNAPS,'%s.txt.gz'%m),'wt') as f: f.write(r.stdout)
    return res
if __name__=='__main__':
    ms=[l.strip() for l in open(sys.argv[1]) if l.strip()]
    with Pool(4) as p, open(sys.argv[2],'w') as out:
        for i,res in enumerate(p.imap_unordered(go,ms)):
            out.write(json.dumps(res)+'\n'); out.flush()
            if res['score']>=24: print(i,res['m'],res['score'],flush=True)
