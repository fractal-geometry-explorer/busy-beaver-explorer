import sys
from sim import T
def trace(left,right='11100000',every=1):
    n=len(left); tape={i-n:int(c) for i,c in enumerate(left)}; tape[0]=0
    for i,c in enumerate(right[1:]): tape[i+1]=int(c)
    p=0;s='C';t=0
    lo=-n
    while True:
        r=tape.get(p,0)
        if t>0 and p==0: 
            print('RETURN',s,t); return
        row=''.join(('[%s%d]'%(s,tape.get(q,0)) if q==p else str(tape.get(q,0))) for q in range(lo,4))
        print('%5d'%t,row)
        tr=T[(s,r)]
        if tr is None: print('HALT');return
        tape[p]=tr[0];p+=tr[1];s=tr[2];t+=1
trace(sys.argv[1], sys.argv[2] if len(sys.argv)>2 else '11100000')
