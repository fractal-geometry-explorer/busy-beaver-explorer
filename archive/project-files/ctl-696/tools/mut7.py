import re,random,sys
from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
random.seed(int(sys.argv[1])); E=int(sys.argv[3]); mode=sys.argv[4]; K=int(sys.argv[5]); res={}
for trial in range(int(sys.argv[2])):
    i=random.randrange(3000,len(L)); s=L[i][3]; st=ord(L[i][1])-65
    T=tok(s); a=0
    while T[a] in ('0','10'): a+=1
    n=len(T); keep=n-K   # tokens from keep on untouched
    U=T[:a]
    if mode=='words':   # randomize words, keep defects
        U+= [random.choice(['111','110']) if t in('111','110') else t for t in T[a:keep]]
    elif mode=='deftype':  # also swap defect type 0<->10 
        U+= [random.choice(['111','110']) if t in('111','110') else random.choice(['0','10']) for t in T[a:keep]]
    elif mode=='shuffle': # random tokens, same defect density
        nd=sum(t in('0','10') for t in T[a:keep]); m=keep-a
        pos=set(random.sample(range(m),nd))
        U+=[random.choice(['0','10']) if k in pos else random.choice(['111','110']) for k in range(m)]
    U+=T[keep:]
    cand=''.join(U)+'1'
    if P.search(cand): res['Pin']=res.get('Pin',0)+1; continue
    x,sx=cand,st; out='ok'
    for e in range(E):
        r,sx2=epoch(x,sx)
        if r=='HALT': out='HALT'; break
        x,sx=r,sx2
    res[out]=res.get(out,0)+1
print(mode,K,res)
