import random, subprocess, sys, collections
def D(j): return 3 if j==0 else 2*4**j
def F(V):
    out=subprocess.run(['./cyc']+[str(x) for x in V],capture_output=True,text=True,env={'MAXC':'1'}).stdout
    if out.startswith('BAD'): return None
    return list(map(int,out.split('V:')[1].split()))
def ok(V):
    R=V[::-1]
    return all(R[j]%D(j)!=D(j)-1 for j in range(1,len(R)))
rng=random.Random(int(sys.argv[2])); C=collections.Counter()
for it in range(int(sys.argv[1])):
    k=rng.randint(1,6)
    R=[]
    for j in range(k+1):
        d=D(j); m=rng.choice([0,1,1,2,5,20])
        v=rng.randrange(0,d*m+d)
        R.append(v)
    V=R[::-1]
    if not ok(V): continue
    W=F(V)
    if W is None: C['BAD']+=1; print('BAD',V,flush=True) if C['BAD']<15 else None
    elif not ok(W): C['notok']+=1; print('NOTOK',V,'->',W) if C['notok']<15 else None
    else: C['ok']+=1
print(C)
