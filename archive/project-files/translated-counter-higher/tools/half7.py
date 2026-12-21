from half4 import *
from tm import rle
import sys
def go(ws,d0,steps,ks=[30,126],every=None,lo=-12,hi=14):
    l0=[1]*3+[0]+[1]*50
    left=l0+sp([0],[1,1,1,0])+sp(*[Rl[d] for d in ws])+sp(Rl[d0])+sp([0,0],[0,1,1,1])
    right=[0,0,0]
    for k in ks: right+=[0]*k+[1]*6
    right+=[0]*6+[1]*12+[0,0,1,1,1,1]
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    h=-1;q=0;L=len(left)
    def show(step):
        s=''
        for i in range(-L+54,hi):
            if i==h: s+='['+'ABCDEF'[q]+']'
            s+=str(tape.get(i,0))
        print(step,s)
    prevd=None
    for step in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)]
        if d!=prevd: show(step)
        prevd=d
        tape[h]=w;h+=d;q=nq
go(sys.argv[1],sys.argv[2],int(sys.argv[3]))
