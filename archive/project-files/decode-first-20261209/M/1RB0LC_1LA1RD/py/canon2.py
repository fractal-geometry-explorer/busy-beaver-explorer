import sys
from trip import load
from sim import T
S='ABCDEF'
step=int(sys.argv[1]); until=int(sys.argv[2])
h,s,tape=load(step)
pad=200
tape=[0]*pad+tape+[0]*20000; h+=pad
n=step
def toks(tape,i,maxn=30):
    out=[]
    while len(out)<maxn:
        k=0
        while tape[i]==0 and tape[i+1]==1: k+=1; i+=2
        if k==0 or tape[i]!=0: out.append('?'); break
        out.append(k); i+=1
    return out
last=None
while n<until:
    b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
    if s==0 and tape[h-3:h]==[0,1,1]:
        tk=toks(tape,h,3)
        if last is None or n-last>500: print(n,h,tk)
        last=n
