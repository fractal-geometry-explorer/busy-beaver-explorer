import sys, time
sys.path.insert(0,'/home/user/bbe/tools/sweep')
import gmpy2
from gmpy2 import mpz
from maps import m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ as M
s=tuple(mpz(x) for x in M.START); r=0; R=int(sys.argv[1]); t=time.time()
while True:
    if s[0]==0:
        if r==R: break
        r+=1
    s,_=M.step(s)
m,wl,wv,zl,zv=s; X=zv+(mpz(1)<<wl)-wv
print('round',R,'L',wl,'low64 %x'%(X & ((1<<64)-1)), 'bits(X-2^L)', (X-(mpz(1)<<wl)).bit_length(), time.time()-t)
