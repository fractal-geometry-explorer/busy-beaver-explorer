import random, itertools, sys
W=[[1,1],[1,0],[1,1],[1,0],[1,0],[0,0]]
M=[[1,1],[-1,-1],[1,-1],[1,-1],[1,1],[0,1]]
NX=[[1,5],[2,1],[4,3],[4,1],[0,4],[-1,2]]
PAD=12
def send(st,X,mrow=50):
    pre=[0,1,1,0]*PAD if st==4 else [1,1,0,1]*PAD
    t=pre+list(X); h=0 if st==4 else len(pre); m=mrow; steps=0
    while h>=0:
        if h==len(t):
            if st==5: m+=1; st=2; h-=1; continue
            if m==0: return ('rowout',)
            t+= [1,0,0,1]; m-=1
        b=t[h]; nx=NX[st][b]
        if nx<0: return ('HALT',)
        t[h]=W[st][b]; h+=M[st][b]; st=nx; steps+=1
        if steps>10**6: return ('long',)
    k=0
    while k+4<=len(t) and t[k:k+4]==[0,1,1,0]: k+=4
    rest=t[k:]
    return ('BD'[st==3] if st in (1,3) else 'ret'+'ABCDEF'[st], k//4-PAD, rest)
