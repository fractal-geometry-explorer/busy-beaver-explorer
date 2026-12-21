exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
Zb={'m':[1,1,1,0,0,0]+[1]*10,'0':[1,1,1,0,0]+[1]*10,'1':[0,1,1,1,0,0,0]+[1]*10,'2':[0,1,1,1,0,0]+[1]*10,'3':[0,0,1,1,1,0,0,0]+[1]*10}
SENT=[0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0]
DEEP=dec['2']+dec['0']+dec['1']
ErS={d:''.join(map(str,Er[d])) for d in Er}
def rs(R):
    R=list(R)
    while R and R[-1]==0: R=R[:-1]
    return ''.join(map(str,R))
def parse_lst(Ln):
    # near-first list: [1,0] + Rl a + Rl b + [1] + rest
    if Ln[:2]!=[1,0]: return None
    out=[]
    i=2
    for k in range(2):
        for d in 'm0123':
            if Ln[i:i+len(Rl[d])]==Rl[d]: out.append(d); i+=len(Rl[d]); break
        else: return ('?',''.join(map(str,Ln[i:])))
    return (out, ''.join(map(str,Ln[i:])))
for d0 in 'm0123':
  for e in 'm0123':
    L=dec[e]+DEEP; R=[1,1]+Zb[d0]+SENT+[0]*30; q='C'; out=None
    for s in range(5000):
      if q=='C' and R[:6]==[1]*6 and R[6:6+len(SENT)]==SENT:
        out=('done',s,parse_lst(L[:len(L)-len(DEEP)])); break
      if len(L)==len(DEEP)+1 and q=='A' and R[0]==0:
        m=[x for x in Er if rs(R).startswith('0'+ErS[x])]
        out=('pass2',s,'Er',m, rs(R)[1+len(ErS[m[0]]):] if m else rs(R)); break
      x=tm[(q,R[0])]
      if x is None: out='HALT'; break
      w,dd,n=x; R[0]=w
      if dd=='R': L.insert(0,R.pop(0)); R.append(0)
      else: R.insert(0,L.pop(0))
      q=n
    print('d0',d0,'e',e,out)
