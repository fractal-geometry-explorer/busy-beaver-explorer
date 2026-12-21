exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
import itertools
for d0 in 'm0123':
  res=set()
  for d1 in 'm0123':
    for tailbits in itertools.product([0,1],repeat=4):
      L=[1,0]+Rl[d0]+Rl[d1]+Rl['2']; R=[0]+[1]*6+[0]*4+list(tailbits)+[0]*30; q='C'; n0=len(L)-len(Rl[d0])-2
      for s in range(3000):
        if q=='A' and len(L)==n0:
            res.add((''.join(map(str,R[:4+len(Rl[d0])+2+11-4])), s)); break
        x=tm[(q,R[0])]
        if x is None: res.add('HALT'); break
        w,dd,n=x; R[0]=w
        if dd=='R': L.insert(0,R.pop(0)); R.append(0)
        else:
            if not L: res.add('esc'); break
            R.insert(0,L.pop(0))
        q=n
  print(d0,res)
