import subprocess,random,sys,re,collections
from concurrent.futures import ThreadPoolExecutor
seed=int(sys.argv[1]); N=int(sys.argv[2]); steps=sys.argv[3]
random.seed(seed)
def kind(toks):
    if toks[:2]==['D0','o']: return 'P'
    if toks[:2]==['D1','o']: return 'Y' if len(toks)>2 and toks[2][0]=='A' else 'U'
    t=toks[0]
    if t[0]=='D':
        n=int(t[1:]); c={1:'stop',2:'word',0:'merge'}[n%3]
        return c+('-end' if toks[1:3]==['D0','o'] else '')
    return 'other:'+' '.join(toks[:3])
def job(i):
    rnd=random.Random(seed*100000+i)
    j=rnd.randint(0,4); L=rnd.randint(0,14)
    ds=[1]+[rnd.choice([1,1,1,1,3,3,5,7]) for _ in range(L)]
    out=subprocess.run(["./allodd",str(6*j+6),",".join(map(str,ds)),"0001",steps],capture_output=True,text=True).stdout
    res=[]
    for line in out.splitlines():
        if line.startswith('HALT'): res.append(('HALT',ds,j)); continue
        m=re.match(r'(\d+) r(\d+) n(\d+) f(\d) o(\d) \[(.*?)\] \|(.*)',line)
        if not m or int(m.group(1))<=20: continue
        d1=m.group(6).split(',')[0]
        res.append((kind(m.group(7).split()), int(m.group(2))%2, d1, line[:160], ds, j))
    return res
C=collections.Counter(); ex={}
with ThreadPoolExecutor(4) as ex_:
    for res in ex_.map(job,range(N)):
        for r in res:
            if r[0]=='HALT': C['HALT']+=1; print(r); continue
            k=(r[0],'r_even' if r[1]==0 else 'r_odd','d1='+r[2])
            C[k]+=1
            if k[0] not in ('stop','P','stop-end') and k not in ex: ex[k]=r; print('EX',r,flush=True)
for k,v in sorted(C.items(),key=str): print(k,v)
