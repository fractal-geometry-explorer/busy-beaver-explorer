import sys
from collections import Counter
N=int(sys.argv[1])
L=[1];R=[];d='>';steps=1;C=Counter();first={}
def pk(S,i): return S[-1-i] if i<len(S) else 0
def pop(S,k):
    for _ in range(k):
        if S: S.pop()
def push(S,b):
    for x in reversed(b): S.append(x)
while steps<N:
    if d=='>':
        a,b,c,e=(pk(R,i) for i in range(4))
        if a==1: k='>1';pop(R,1);push(L,[0]);steps+=1
        elif b==0: k='>00';steps+=9 if c else 5;pop(R,3);push(R,[0,1,1]);d='<'
        elif c==0: print('HALT',steps);break
        elif e==0: k='>0110';pop(R,4);push(L,[0,1,1,0]);steps+=6
        else: k='>0111';pop(R,4);push(R,[0,0,0,0]);d='<';steps+=7
    else:
        a,b,c,e=(pk(L,i) for i in range(4))
        if a==0 and b==0: k='<00';pop(L,2);push(L,[0,1]);d='>';steps+=3
        elif a==0 and c==0: k='<010';pop(L,3);push(R,[0,1,1]);steps+=3
        elif a==0 and e==0: k='<0110';pop(L,4);push(R,[0,1,1,1]);steps+=12
        elif a==0:
            r=pk(R,0);pop(L,4);pop(R,1);steps+=9
            if r==0: k='<0111/0';push(L,[1,1,0,0]);push(R,[1]);d='>'
            else: k='<0111/1';push(L,[1,0,0]);push(R,[0,0])
        elif b==0: k='<10';pop(L,2);push(R,[0,0]);steps+=2
        elif c==0: k='<110';pop(L,3);push(R,[0,1,1]);steps+=7
        else:
            r=pk(R,0);k='<111';pop(L,3);pop(R,1);push(L,[0]);push(R,[0,1,1]);steps+=8 if r==0 else 12
    C[k]+=1
    if k in ("<10","<0111/0") and C[k]<=12: print(k,steps,len(L),"".join(map(str,L[::-1]))[:30])
    first.setdefault(k,steps)
print(steps,dict(C));print(first);print(len(L),len(R))
