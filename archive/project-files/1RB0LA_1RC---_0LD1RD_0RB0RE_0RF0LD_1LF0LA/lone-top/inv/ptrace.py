import sys
exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
Erp={'m':[1,1,1,0,1,1,1],'0':[1,1,1,1,1,1],'1':[0,1,1,1,0,1,1,1],'2':[0,1,1,1,1,1,1],'3':[0,0,1,1,1,0,1,1,1]}
def dec_ers(R):
    R=R[4:]; out=[]
    while True:
        best=None
        for d,c in Erp.items():
            if R[:len(c)]==c and (best is None or len(c)>len(Erp[best])): best=d
        # prefer exact tokens followed by token start; greedy longest may misparse; try all
        if best is None: break
        out.append(best); R=R[len(Erp[best]):]
    return ''.join(out), ''.join(map(str,R))[:40]
def lparse(L):
    # L near-first: [1,0] + Rl d0 + Rl ... + base [1,1,1,0,0]
    if L[:2]!=[1,0]: return None
    i=2; ds=[]
    while L[i:i+5]!=[1,1,1,0,0]:
        for d in 'm0123':
            if L[i:i+len(Rl[d])]==Rl[d]: ds.append(d); i+=len(Rl[d]); break
        else: return ('?',''.join(map(str,L[i:i+20])))
    return ''.join(reversed(ds))
d0,ws,MX=sys.argv[1],sys.argv[2],int(sys.argv[3])
L=[1,0]+Rl[d0]
for d in reversed(ws): L+=Rl[d]
L+=[1,1,1,0,0]+[1]*15
R=[0]+[1]*6+[0]*12+[1]*6+[0]*40; q='C'
def rs(R):
    R=list(R)
    while R and R[-1]==0: R=R[:-1]
    return ''.join(map(str,R))
for s in range(MX):
    if q=='A' and R[:4]==[0]*4 and L[:5]==[1,1,1,0,0]: print(s,'at base: Ers(rev)',dec_ers(R))
    if q=='C' and L[:2]==[1,0]:
        p=lparse(L)
        if p and not isinstance(p,tuple): print(s,'RecT ws+d0 (top first)',p,'r',rs(R)[:30])
    x=tm[(q,R[0])]; w,dd,n=x; R[0]=w
    if dd=='R': L.insert(0,R.pop(0)); R.append(0)
    else: R.insert(0,L.pop(0))
    q=n
