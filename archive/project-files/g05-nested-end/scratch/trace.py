import sys
from tm import *
from lp import runlp
from tok import tk
r=int(sys.argv[1]); ds=list(map(int,sys.argv[2].split(","))); maxn=int(sys.argv[3])
t,p,st=build(r,ds)
last=[None]
def cb(n,c,t,p,st):
    if c is None: print("HALT",n); return "stop"
    T="".join(map(str,t[p:])).rstrip("0")
    s=tk(T)
    print(n,c[0],c[1] if len(c[1])<25 else "...%d"%len(c[1]),"|",s[:150])
runlp(t,p,st,maxn,cb)
