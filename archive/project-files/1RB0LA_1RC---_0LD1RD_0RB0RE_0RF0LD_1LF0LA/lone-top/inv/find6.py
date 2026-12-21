import sys
exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
d0,ws=sys.argv[1],sys.argv[2]  # ws top-first string
L=[1,0]+Rl[d0]
for d in reversed(ws): L+=Rl[d]
L+=[1,1,1,0,0]+[1]*15
R=[0]+[1]*6+[0]*12+[1]*6+[0]*40; q='C'
def show(L,R): return ''.join(map(str,L[::-1]))+' | '+''.join(map(str,R[:30]))
for s in range(100000):
    if q=='C' and R[:7]==[1]*6+[0]: print(s,show(L,R)); break
    x=tm[(q,R[0])]; w,dd,n=x; R[0]=w
    if dd=='R': L.insert(0,R.pop(0)); R.append(0)
    else: R.insert(0,L.pop(0))
    q=n
print('start',show([1,0]+Rl[d0]+sum([Rl[d] for d in reversed(ws)],[])+[1,1,1,0,0]+[1]*15,[0]+[1]*6+[0]*12))
Zb={'m':[1,1,1,0,0,0]+[1]*10,'0':[1,1,1,0,0]+[1]*10,'1':[0,1,1,1,0,0,0]+[1]*10,'2':[0,1,1,1,0,0]+[1]*10,'3':[0,0,1,1,1,0,0,0]+[1]*10}
L=[1,0]+Rl[d0]
for d in reversed(ws): L+=Rl[d]
L+=[1,1,1,0,0]+[1]*15
R=[0]+[1]*6+[0]*12+[1]*6+[0]*40; q='C'
for s in range(100000):
    if q=='C' and R[:2+len(Zb[d0])]==[1,1]+Zb[d0]: print('exit-start',s,show(L,R))
    if q=='A' and R[:4]==[0]*4 and L[:5]==[1,1,1,0,0]: print('at base',s,show(L,R))
    if q=='C' and R[:7]==[1]*6+[0]: print(s,show(L,R)); break
    x=tm[(q,R[0])]; w,dd,n=x; R[0]=w
    if dd=='R': L.insert(0,R.pop(0)); R.append(0)
    else: R.insert(0,L.pop(0))
    q=n
