# Myhill-Nerode classes of a block of n counter bits, all 2^n configurations, any input stream over {A,D,F}:
# column 3 for the outcome "first exit is A / is D or F", column 4 for the exact first exit. python3 block_nerode.py 16
import sys
def step(s,c):
    if s==0:
        if c==2: return 1,0
        if c==1: return 0,2
        return 0,-1
    else:
        if c==2: return 0,2
        return 1,(1 if c==0 else 0)
def trans(conf,n,c):
    # conf bits: bit i = level i (0 = bottom)
    for i in range(n):
        b=(conf>>i)&1
        nb,c=step(b,c)
        conf=(conf&~(1<<i))|(nb<<i)
        if c<0: return conf,None
    return conf,c   # exited with c
def classes(n,mode):
    N=1<<n
    T=[[trans(x,n,c) for c in range(3)] for x in range(N)]
    # outputs: exit type mapped
    def o(c):
        if c is None: return -1
        if mode=='AH': return 0 if c==0 else 1
        return c
    cls=[0]*N
    k=1
    while True:
        sig={}
        new=[]
        for x in range(N):
            key=(cls[x],)+tuple((o(T[x][c][1]), cls[T[x][c][0]] if T[x][c][1] is None else -1) for c in range(3))
            new.append(sig.setdefault(key,len(sig)))
        if len(sig)==k: return k
        k=len(sig); cls=new
for n in range(1,int(sys.argv[1])+1):
    print(n, 2**n, classes(n,'AH'), classes(n,'ADF'))
