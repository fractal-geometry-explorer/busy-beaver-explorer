# find canonical moments: head in state A, cells behind '011', right side starts with t5 t5..., and to the left exactly the gadget: we detect first moment in each long trip when the head's position == start of first 5 of the big block, identified by parsing the tokens to the right.
import sys
from trip import load
from sim import T
S='ABCDEF'
step=int(sys.argv[1]); ncyc=int(sys.argv[2])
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
found=0
lo=min(i for i in range(len(tape)) if tape[i]) 
prev=None
while found<ncyc:
    b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
    if s==0 and tape[h-3:h]==[0,1,1]:
        tk=toks(tape,h,8)
        if tk[:6]==[5]*6:
            # require that left part (from lo to h-3) has no long run of tokens: we take first such in the trip
            lft=''.join(map(str,tape[:h])).lstrip('0')
            if prev is None or n-prev>2000:
                print(n,'A', 'left:',lft[-60:], 'len',len(lft), 'right toks', tk)
                found+=1
            prev=n
