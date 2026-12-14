import sys,itertools,subprocess,multiprocessing as mp
v=open(sys.argv[1]).read().split(); mode=int(v[0]); nl=int(v[1]); L=list(map(int,v[2:2+nl])); R=list(map(int,v[3+nl:]))
m=int(sys.argv[2]); K=int(sys.argv[3]); budget=sys.argv[4]; j1,j2=int(sys.argv[5]),int(sys.argv[6]); C=4
runsL=[(k,len(list(g))) for k,g in itertools.groupby(L)]
def build(rl): return [k for k,n in rl for _ in range(n)]
jobs=[(d1,d2) for d1 in range(-K,K+1) for d2 in range(-K,K+1) if runsL[j1][1]+m*d1>=C and runsL[j2][1]+m*d2>=C]
def one(job):
    d1,d2=job; rl=list(runsL)
    rl[j1]=(rl[j1][0],rl[j1][1]+m*d1); rl[j2]=(rl[j2][0],rl[j2][1]+m*d2)
    L2=build(rl)
    inp=f"{mode} {len(L2)} {' '.join(map(str,L2))} {len(R)} {' '.join(map(str,R))}\n"
    out=subprocess.run(['./m13',budget],input=inp,capture_output=True,text=True).stdout.strip()
    return job,out
hal=[]
with mp.Pool(4) as p:
    for job,out in p.imap_unordered(one,jobs,chunksize=8):
        if not out.startswith('NOHALT'): hal.append((job,out))
print('runs',runsL[j1],runsL[j2],'m',m,'jobs',len(jobs),'halts',len(hal))
for h in sorted(hal)[:40]: print(h)
