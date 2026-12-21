import sys
exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
tm2={}
for (q,b),v in tm.items(): tm2[(q,b)]=None if v is None else v
def runesc(L,q,R,maxs=100000):
    L=list(L); R=list(R)+[0]*200
    for s in range(maxs):
        x=tm2[(q,R[0])]
        if x is None: return ('HALT',s,L,q,R)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0))
        else:
            if not L: return ('escL',s,L,n,R)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
def rs(R):
    while R and R[-1]==0: R=R[:-1]
    return ''.join(map(str,R))
for d in 'm0123':
    for k in (4,5,6,8,12):
        res=runesc(dec[d],'C',[0]+[1]*6+[0]*k+[1]*6+[0]*3+[1,0,1])
        print(d,k,res[0],res[1],res[3] if res[0]=='escL' else '', rs(res[4]) if res[0]=='escL' else '')
