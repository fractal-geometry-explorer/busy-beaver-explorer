import random, itertools
from collections import Counter
T={('A',0):(1,1,'B'),('A',1):(0,1,'E'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(1,-1,'A'),('C',1):(1,-1,'D'),
   ('D',0):(1,-1,'C'),('D',1):(1,-1,'F'),('E',0):(0,-1,'C'),('E',1):(0,-1,'B'),('F',0):(1,-1,'E')}
def blocks(cells):
    # cells start with 0: parse 0 1^a 0 1^b ...
    s=''.join(map(str,cells)).rstrip('0')
    return [len(b) for b in s.split('0')[1:]] if s.startswith('0') else None
def firstexit8(tail):
    tape=[0,1]*4+[1,1]+tail+[0]*50; h=8; s='B'
    for n in range(10**6):
        k=(s,tape[h])
        if k not in T: return None
        w,d,s2=T[k]; tape[h]=w; h+=d; s=s2
        if h==7: return s, tape[6:]
    return None
C=Counter(); ex=[]
for nb in range(0,7):
    for bl in itertools.product(range(0,5),repeat=nb):
        tail=[]
        for b in bl: tail+=[0]+[1]*b
        r=firstexit8(tail)
        if r and r[0]=='B':
            Y=blocks(r[1])
            C[tuple(Y[:4]) if Y else None]+=1
print(len(C)); print(sorted(C.items(), key=lambda x:-x[1])[:25])
print(sorted(Counter(k[1] if k and len(k)>1 else None for k in C.elements()).items(), key=str))
