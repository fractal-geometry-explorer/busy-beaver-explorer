import sys, json, gzip
sys.path.insert(0,'/home/user/bbe/tools/sweep')
from gmpy2 import mpz
from maps import m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ as M
d=json.load(gzip.open(sys.argv[1]))
s=tuple(int(x,16) if k=='i' else x for k,x in d['state']); s=tuple(mpz(x) if isinstance(x,int) else x for x in s)
r=d['labels'].get('m2odd',0)+d['labels'].get('toM0',0)
while s[0]!=0:
    s,lab=M.step(s)
    if lab in ('m2odd','toM0'): r+=1
m,wl,wv,zl,zv=s; X=zv+(mpz(1)<<wl)-wv
print(r, wl, '%x'%(X&((1<<64)-1)), (X-(mpz(1)<<wl)).bit_length())
