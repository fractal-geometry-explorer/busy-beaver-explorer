from p9 import *
def allrec(tp,REP,G=200,steps=3000):
    l0=[1]*3+[0]+[1]*60
    base=[0,0,1,1,1] if tp=='L' else [0,0]+[1]*SPT[tp][0]+[0]+[1]*SPT[tp][1]
    left=l0+base
    for d in REP: left+=[0]+[1]*SPT[d][0]+[0]+[1]*SPT[d][1]
    right=[0]*11+[1]*7+[0]*G+[1]*6+[0]*200
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    lo=-len(left)+4
    h=0;q=0;out=[]
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if q==2:
            t=parse(tape,h,lo)
            if t and len(t)>=2*len(REP):
                wall=0;i=lo
                while tape.get(i,0)==1: wall+=1;i+=1
                out.append((st,h,wall,t,''.join(str(tape.get(i,0)) for i in range(h,h+24))))
    return out
import sys
for o in allrec(sys.argv[1],sys.argv[2]): print(o)
