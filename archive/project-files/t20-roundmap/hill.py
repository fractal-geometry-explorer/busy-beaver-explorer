import sys, random
sys.path.insert(0,'.')
from qweight import *
random.seed(int(sys.argv[1]))
def score(u):
    if not u or not is_dyck_prefix(u): return -1,None
    v=nxt(u)
    if v is None or lead(v)<5: return -1,None
    try: _,G,d=round_data(v); return float(d),v
    except AssertionError: return 99,v
best=0
for rest in range(int(sys.argv[2])):
    u='V'*random.randint(2,8)+''.join(random.choice('VVKQ') for _ in range(random.randint(2,30)))
    s,v=score(u)
    for step in range(400):
        w=list(u); op=random.random(); i=random.randrange(len(w)+1)
        if op<0.4 and i<len(w): w[i]=random.choice('VKQ')
        elif op<0.7: w.insert(i,random.choice('VKQ'))
        elif i<len(w): del w[i]
        w=''.join(w); s2,v2=score(w)
        if s2>=s: u,s,v=w,s2,v2
    if s>best or s>0.5:
        best=max(best,s); print("%.5f"%s,u,'->',v)
print("best",best)
