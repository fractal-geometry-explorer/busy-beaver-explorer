import sys
exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
d0,ws=sys.argv[1],sys.argv[2]
L=[1,0]+Rl[d0]
for d in reversed(ws): L+=Rl[d]
L+=[1,1,1,0,0]+[1]*15
R=[0]+[1]*6+[0]*12+[1]*6+[0]*40; q='C'
def rs(R):
    R=list(R)
    while R and R[-1]==0: R=R[:-1]
    return ''.join(map(str,R))
ErS={d:''.join(map(str,Er[d])) for d in Er}
def ers(s):
    out=[]
    s=s[1:]  # leading [0]
    while True:
        for d in 'm0123':
            if s.startswith(ErS[d][1:] if not out else ErS[d][1:]) and False: pass
        break
    return s
for s in range(100000):
    if q=='A' and R[:4]==[0]*4 and L[:5]==[1,1,1,0,0]: print('at base',s,rs(R))
    if q=='C' and R[:2]==[1,0] and L[:2]==[1,0] and s>0: print('rect?',s,''.join(map(str,L[::-1][15:])),rs(R)[:24])
    if s>int(sys.argv[3]) : break
    x=tm[(q,R[0])]; w,dd,n=x; R[0]=w
    if dd=='R': L.insert(0,R.pop(0)); R.append(0)
    else: R.insert(0,L.pop(0))
    q=n
