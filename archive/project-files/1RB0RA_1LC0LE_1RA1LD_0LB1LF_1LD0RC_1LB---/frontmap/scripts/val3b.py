import sys,json,pickle
from lstep3 import lstep3,same
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py')
import frontmap as F
sys.set_int_max_str_digits(0)
ok=bad=none=0
for fn in sys.argv[1:]:
    rows=pickle.load(open(fn,'rb'))
    for ls,j,g in rows:
        if g is None: continue
        cur=ls
        for _ in range(j):
            cur=lstep3(cur)
            if cur is None: break
        if cur is None: none+=1; continue
        if not same(cur,g):
            bad+=1
            if bad<8: print('BAD',ls[:2],ls[3][:5],j,'->',g[:2],g[3][:6],'got',cur[:2],cur[3][:6])
        else: ok+=1
print(ok,bad,none)
