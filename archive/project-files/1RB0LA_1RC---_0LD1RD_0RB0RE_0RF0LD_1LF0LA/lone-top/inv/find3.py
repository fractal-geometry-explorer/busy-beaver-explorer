exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
def rs(R):
    R=list(R)
    while R and R[-1]==0: R=R[:-1]
    return ''.join(map(str,R))
DEEP=Rl['2']+Rl['0']+Rl['2']
ErS={d:''.join(map(str,Er[d])) for d in Er}
for d1 in 'm0123':
  for d0 in 'm0123':
    L=[1,0]+Rl[d0]+Rl[d1]+DEEP; R=[0]+[1]*6+[0]*12+[0]*40; q='C'
    out=None
    for s in range(5000):
        if q=='A' and R[:4]==[0,0,0,0] and len(L)==len(DEEP):
            out=rs(R); break
        x=tm[(q,R[0])]
        if x is None: out=('HALT',); break
        w,dd,n=x; R[0]=w
        if dd=='R': L.insert(0,R.pop(0)); R.append(0)
        else: R.insert(0,L.pop(0))
        q=n
    m=[e for e in Er if out and out[1:].startswith(ErS[e])]
    print('d1',d1,'d0',d0,'->',out, 'Er match',m, out[1+len(ErS[m[0]]):] if m else '')
