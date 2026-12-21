import json,re,os,collections
out=json.load(open('/home/user/work/miner/near.json'))
skip=re.compile(r'^(Indv|CTLv|RWL_mod_v|CPS_LRU_v|RWLAccHaltv|TCv|NG_v|IndHaltv|FARv|RRBAv|RRBAHaltv|LongLoopv|RWLAcc_v|LongAccv|LongAccHaltv|CTL|CPS|RWL|Cubic|HaltingCryptid)')
def mirror(t): return t.replace('L','x').replace('R','L').replace('x','R')
def trans(t): return [t[i*7+b*3:i*7+b*3+3] for i in range(6) for b in range(2)]
def norm(x): return '---' if x[0]=='-' else x
def dist(a,b): return sum(1 for x,y in zip(map(norm,trans(a)),map(norm,trans(b))) if x!=y)
jobs=[];seen=set()
for h,d,t,fs in sorted(out,key=lambda o:o[1]):
    for f in fs:
        if skip.match(f): continue
        mir = dist(h,t)!=d
        key=(h,f)
        if sum(1 for j in jobs if j['h']==h and j['f']==f)>=2: continue
        jobs.append(dict(h=h,t=t,f=f,d=d,mirror=mir))
for i,j in enumerate(jobs): j['id']='TX%03d'%i
json.dump(jobs,open('/home/user/work/tx/jobs.json','w'),indent=0)
print(len(jobs), collections.Counter(j['mirror'] for j in jobs), collections.Counter(j['d'] for j in jobs))
