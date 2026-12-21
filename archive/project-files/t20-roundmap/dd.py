import sys, random
sys.path.insert(0,'.')
from qweight import *
random.seed(int(sys.argv[1])); B={}; seqs=[]
for it in range(int(sys.argv[2])):
    k=random.randint(1,30)
    u=nxt('V'*random.randint(1,6)+''.join(c if c=='V' else random.choice('KQ') for c in random_dyck(k)))
    if u is None: continue
    ds=[]
    for r in range(12):
        try: new,G,d=round_data(u)
        except AssertionError: ds.append(None); break
        ds.append(float(d)); u=new
        if len(u)>3000: break
    seqs.append(ds)
    for x,y in zip(ds,ds[1:]):
        if x is None or y is None: continue
        b=round(x,1); B[b]=max(B.get(b,0),y)
for b in sorted(B): print("delta~%.1f  max next delta %.4f"%(b,B[b]))
print("max over orbits of delta after round 2:", max(max(s[2:]) for s in seqs if len(s)>2 and None not in s))
print("max sum of consecutive pair:", max(x+y for s in seqs for x,y in zip(s,s[1:]) if x is not None and y is not None))
