# classify the first RecT after r = 0 1^6 0^m X (odd gap before a marker), per low digit d0, random higher digits
exec(open('hop.py').read().split("ok=0; bad=0")[0])
from collections import Counter
C=Counter(); ex={}
for t in range(N):
    while True:
        n=rng.randint(1,8); digs=[rng.choice([-1,0,1,2,2,3]) for _ in range(n)]
        d0=digs[-1]; ws=digs[:-1]; lowc=3 if d0 in (2,3) else d0
        if d0!=-1 and ok_scan(ws+[lowc]): break
    m=rng.randint(9,30)
    L=mkL(rng.randint(9,60),digs); L_before=copy.deepcopy(L)
    R=[[0,1],[1,6],[0,m],[1,6],[0,40]][::-1]; s=2; h=pop1(R)
    res=None
    for i in range(20000):
        if s==2 and i>0:
            p=parse_rect()
            if p is not None:
                rp=[[h,1]]+[list(x) for x in R[::-1]]
                M=[]
                for a,b in rp:
                    if M and M[-1][0]==a: M[-1][1]+=b
                    else: M.append([a,b])
                if M and (M[0][0]==0 or M[0]==[1,6]):
                    word,dd0,tp,zi=p
                    used = 1+6+m+6+40 - sum(b for a,b in M)
                    rs=' '.join(('0^%d'%b if a==0 else '1^%d'%b) if not(a==0 and b>12) else '0^B' for a,b in M[:3])
                    res=(NAME[d0], 'ws:'+''.join(NAME[x] for x in ws)+' -> '+''.join(NAME[x] for x in word)+' d0:'+NAME[dd0], 'r: '+rs, 'used %d'%used)
                    break
        tt=T[(s,h)]; w,d,nq=tt
        if d==1: push(L,w,1); h=pop1(R)
        else: push(R,w,1); h=pop1(L)
        s=nq
    key=(res[0],res[2][:9] if res else None)
    C[key]+=1; ex.setdefault(key,[]).append(res)
for k,v in sorted(C.items(), key=lambda x:str(x)):
    print(v,k,ex[k][:3])
