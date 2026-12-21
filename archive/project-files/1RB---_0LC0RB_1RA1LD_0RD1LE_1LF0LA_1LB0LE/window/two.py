import sys,random,itertools; TW=sys.argv[:]; sys.argv=['x','1','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fracv.py').read().split('random.seed(int(FV[1]))')[0])
st={}; worst=None
cases=[]
for k in range(4,41,3):
    n=k+8
    pats=[['a']*n,['b']*n]
    for j in range(n): 
        p=['a']*n; p[j]='b'; pats.append(p)
        q=['b']*n; q[j]='a'; pats.append(q)
    for p in pats: cases.append(['D']*k+p)
random.seed(1)
for F in cases:
    if not okf(F) or Sof(Pt+F)>9: continue
    for I in Is:
        X=P+''.join(T[c] for c in ''.join(F)+I)
        try:
            X1=epoch(X); t1=toks(X1)
            if inv(t1): r='1'
            else:
                X2=epoch(X1); t2=toks(X2)
                r='2' if inv(t2) else ('3' if inv(toks(epoch(X2))) else 'NO')
        except Halt: r='HALT'
        st[r]=st.get(r,0)+1
        if r in ('NO','HALT') and worst is None: worst=(''.join(F),I)
print(len(cases),st,worst)
mx=0
for F in cases:
    if not okf(F) or Sof(Pt+F)>9: continue
    for I in Is:
        X1=epoch(P+''.join(T[c] for c in ''.join(F)+I)); t1=toks(X1)
        if inv(t1): continue
        assert ''.join(t1[:40])==''.join(Pt)
        f=flush(''.join(t1[40:]),300000); mx=max(mx,f if f else 10**9)
print('max flush in the intermediate epoch',mx)
