import random,sys
from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
E=60;K=12
def run(U,st):
    x,sx=''.join(U)+'1',st
    for e in range(E):
        r,sx2=epoch(x,sx)
        if r=='HALT': return True
        x,sx=r,sx2
    return False
random.seed(int(sys.argv[1])); found=0
for trial in range(400):
    i=random.randrange(3000,len(L)); s=L[i][3]; st=ord(L[i][1])-65
    T=tok(s); a=0
    while T[a] in ('0','10'): a+=1
    keep=len(T)-K
    U=T[:a]+[random.choice(['111','110']) if t in('111','110') else t for t in T[a:keep]]+T[keep:]
    if P.search("".join(U)+"1") or not run(U,st): continue
    # revert changed positions greedily
    diff=[k for k in range(len(T)) if U[k]!=T[k]]
    for k in diff:
        V=U[:]; V[k]=T[k]
        if not P.search("".join(V)+"1") and run(V,st): U=V
    diff=[k for k in range(len(T)) if U[k]!=T[k]]
    print('event',i,'ntok',len(T),'minimal diffs',[(k,T[k],U[k]) for k in diff])
    for k in diff:
        lo=max(0,k-8); print('  orig ',' '.join(T[lo:k+8])); print('  mut  ',' '.join(U[lo:k+8]))
    # distance to right end in tokens
    print('  tokens from right end', [len(T)-k for k in diff])
    found+=1
    if found>=3: break
