import random, subprocess, sys
from multiprocessing import Pool
rows=[list(map(int,l.split('V:')[1].split())) for l in open('/tmp/vA.txt') if ' V:' in l and not l.startswith('SIX')]
def job(seed):
    r=random.Random(seed)
    c=r.randint(14,26); V=list(rows[c])
    mode=r.choice(['one','all'])
    if mode=='one':
        i=r.randrange(len(V)); V[i]=r.randint(0,2*V[i]+8)
    else:
        V=[r.randint(0,2*x+8) for x in V]
    try:
        out=subprocess.run(['/tmp/vcycle']+list(map(str,V)),env={'MAXC':'14'},capture_output=True,text=True,timeout=60).stdout
    except subprocess.TimeoutExpired as e:
        out=(e.stdout or b'').decode() if isinstance(e.stdout,bytes) else (e.stdout or '')
    six=out.count('SIX'); runs=[w for l in out.splitlines() if l.startswith('SIX') for w in l.split(':')[1].split()]; unm='UNMODELED' in out; bad='BAD' in out
    return (seed,c,mode,six,unm,bad,runs,V if (unm or bad) else None)
if __name__=='__main__':
    N=int(sys.argv[1])
    with Pool(4) as p:
        res=[]
        for x in p.imap_unordered(job,range(N)):
            res.append(x); print('R',x,flush=True)
    import collections
    print(collections.Counter(w for x in res for w in x[6]));print('runs',N,'with SIX',sum(1 for x in res if x[3]),'SIX events',sum(x[3] for x in res),'UNMODELED',sum(x[4] for x in res),'BAD',sum(x[5] for x in res))
    for x in res:
        if x[4] or x[5]: print(x)
