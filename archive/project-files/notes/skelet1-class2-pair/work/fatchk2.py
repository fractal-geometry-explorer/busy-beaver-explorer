import pickle,sys,time
from absrle import oracle,fmtI
from tparse import parse_tokens
it,a,b,n,hist=pickle.load(open(sys.argv[1],'rb'))
st=hist[-1]; t0=time.time()
for j in range(int(sys.argv[2])):
    r=oracle(*st)
    if r=='HALT': print('EXACT ORACLE: HALT after',j,'sweeps from the pre-fatal state'); break
    p=parse_tokens(r)
    if p is None: print('noparse at',j); break
    st=p
    if j%200==0: print(j,round(time.time()-t0),fmtI(st[0][14:20],0,0)); sys.stdout.flush()
else: print('no halt within',j+1)
