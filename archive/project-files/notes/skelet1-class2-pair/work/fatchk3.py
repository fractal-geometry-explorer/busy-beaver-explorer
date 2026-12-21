import pickle,sys
from fastabs import fstep_fb
from absrle import oracle,fmtI
from tparse import parse_tokens
it,a,b,n,hist=pickle.load(open(sys.argv[1],'rb'))
st=hist[-1]
x,aa,bb,r,k=fstep_fb(*st)
print('rule',r,'K~2^%d'%k.bit_length(), fmtI(x[:8],0,0))
st=(x,aa,bb)
for j in range(200000):
    res=oracle(*st)
    if res=='HALT': print('EXACT ORACLE HALT after',j,'more sweeps'); break
    p=parse_tokens(res); st=p
    if j%5000==0: print(j,fmtI(st[0][:6],0,0)); sys.stdout.flush()
else: print('no halt')
