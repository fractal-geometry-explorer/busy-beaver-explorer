import sys,pickle,time,os
ARG=sys.argv[1:]; sys.argv=['x']
from driver2 import *
st=pickle.load(open('/tmp/w/f18d/state.pkl','rb')); c=st['c']
M=12**int(ARG[0]); BIG=10**int(ARG[1])
def red(xs):
    out=[]
    for w,n in xs:
        if n.bit_length()>100000: n=n%M+M*BIG; print('reduced a run of',''.join(map(str,w)),flush=True)
        out.append((w,n))
    return out
c=(red(c[0]),red(c[1]),c[2],c[3]); n=0; t=time.time()
def s(w): return ''.join(map(str,w))
while n<int(ARG[2]):
    res,cmds,c=drive2(c,1); n+=len(cmds)
    if res!='MAXCMDS': print('RES',res,'after',n,'cmds',time.time()-t,'s',flush=True); break
    if n%5000<len(cmds): print(n,'far',[(s(w),m) for w,m in c[1][-6:]] if len(c[1])>6 else 'head at far end',flush=True)
else: print('no result after',n)
