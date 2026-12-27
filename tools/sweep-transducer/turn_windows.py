import sys
tm=sys.argv[1]; N=int(sys.argv[2]); K=int(sys.argv[3]); H=8
T={}
for i,b in enumerate(tm.split('_')):
    for r in range(2):
        t=b[3*r:3*r+3]; T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
SZ=1<<16; tape=bytearray(SZ); pos=SZ//2; q=0; d=1; ext=pos; lo=hi=pos
S={'L':set(),'R':set()}; ne=0
for t in range(N):
    w,mv,nq=T[(q,tape[pos])]; tape[pos]=w; pos+=mv; q=nq; lo=min(lo,pos); hi=max(hi,pos)
    e=False
    if d>0:
        if pos>ext: ext=pos
        elif pos<ext-H: e=True; d=-1; ext=pos
    else:
        if pos<ext: ext=pos
        elif pos>ext+H: e=True; d=1; ext=pos
    if e:
        ne+=1; s=''.join(map(str,tape[lo-K:hi+K+1])); p=pos-(lo-K)
        for a in range(0,p-K+1): S['L'].add(s[a:a+K])
        for a in range(p+1,len(s)-K+1): S['R'].add(s[a:a+K])
print(ne,len(S['L']),len(S['R']))
with open(sys.argv[4],'w') as f:
    for sd in 'LR':
        for g in sorted(S[sd]): f.write(f"{sd} {int(g,2):x}\n")
