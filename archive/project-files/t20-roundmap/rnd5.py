import sys, random
sys.path.insert(0,'.')
from qweight import *
random.seed(int(sys.argv[1])); best=(0,None); n=0; dead=0
for it in range(int(sys.argv[2])):
    k=random.randint(1,int(sys.argv[3]))
    w=''.join(c if c=='V' else random.choice('KQ') for c in random_dyck(k))
    # random prefix of a dyck path w/ random extra Vs inserted
    u='V'*random.randint(0,6)+w[:random.randint(0,len(w))]
    if not u or not is_dyck_prefix(u): continue
    v=nxt(u)
    for r in range(3):
        if v is None: break
        if lead(v)>=5:
            n+=1
            try: _,G,d=round_data(v)
            except AssertionError: dead+=1; print("DEAD a>=5:",u,v); d=9
            if d>best[0]: best=(d,v)
        v=nxt(v)
print(n,"a>=5 round words; dead",dead,"max delta_end",float(best[0]),best[1][:120] if best[1] else None)
