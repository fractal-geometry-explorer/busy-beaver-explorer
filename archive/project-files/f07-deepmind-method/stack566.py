import sys
sys.setrecursionlimit(100000)
def backStep(revBs,a,sub,nextD,acc):
    # revBs: list head first
    while True:
        if not revBs: return 'Stuck'
        isP3,bj=revBs[0]; more=revBs[1:]
        if not more:
            if not isP3: return 'Stuck'
            if bj<sub+1: return 'Stuck'
            bp=bj-sub; q,r=divmod(bp,2); aq=a+q
            if r==0:
                if aq<3: return 'Stuck'
                return [(aq,'W1'),(q,nextD)]+acc
            else:
                if aq<2: return 'Stuck'
                return [(aq-1,'P3'),(q+1,nextD)]+acc
        prevB=more[0][1]
        if bj<sub+1 or prevB<3: return 'Stuck'
        bp=bj-sub; q,r=divmod(bp,2); a2=a+q+1
        if r==0:
            revBs,a,sub,nextD,acc=more,a2,1,('W1' if isP3 else 'W2'),[(q,nextD)]+acc
        else:
            revBs,a,sub,nextD,acc=more,a2,2,('P3' if isP3 else 'P2'),[(q+1,nextD)]+acc
def scan(st):
    aAcc=0; addNext=1; revBs=[]; prevSep=True; i=0
    while True:
        if i>=len(st): return 'Stuck'
        nk,d=st[i]; bk=nk+addNext; rest=st[i+1:]
        if d in('P1','P2','P3'):
            if not rest: return 'Stuck'
            na=rest[0][0]
            if bk<2 or na<1: return 'Stuck'
            aAcc+=nk
            if d=='P1': addNext=1; revBs=[(prevSep,bk)]+revBs; prevSep=False
            elif d=='P2': addNext=0; revBs=[(prevSep,bk+1)]+revBs; prevSep=False
            else: addNext=0; revBs=[(prevSep,bk+1)]+revBs; prevSep=True
            i+=1; continue
        if d=='W1':
            if not rest: return 'Stuck'
            na,da=rest[0]
            if bk<2 or na<1: return 'Stuck'
            return backStep([(prevSep,bk-1)]+revBs,aAcc+nk+3,0,'P1',[(na-1,da)]+st[i+2:])
        if d=='W2':
            if not rest: return 'Stuck'
            na,da=rest[0]
            if bk<4 or na<1: return 'Stuck'
            return backStep([(prevSep,bk-3)]+revBs,aAcc+nk+4,0,'W3',[(na-1,da)]+st[i+2:])
        if d=='W3':
            if bk<2: return 'Stuck'
            return backStep([(prevSep,bk-1)]+revBs,aAcc+nk+3,0,'W4',rest)
        if d=='W4':
            if not rest: return 'Stuck'
            if bk>=1 and rest[0][0]>=2: return 'Halted'
            return 'Stuck'
st=[(154,'W1'),(30,'P3'),(10,'W2'),(5,'P2')]
for n in range(3008*64+63+10):
    r=scan(st)
    if r=='Halted': print('halt at',n); break
    if r=='Stuck': print('stuck',n,st[:5]); break
    st=r
    if n%64==63: st=st[:24]
    if n%20000==0: print(n,len(st),[ (x.bit_length(),d) for x,d in st[:6]])
