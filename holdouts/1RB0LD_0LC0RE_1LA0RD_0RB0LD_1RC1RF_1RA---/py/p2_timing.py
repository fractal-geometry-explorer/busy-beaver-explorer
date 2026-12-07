"""When does each P2 window come?  python3 p2_timing.py state.pkl  (a blockjump job state with its log)
For each P2: is it long, steps since the last jump end, and how far the left end moved out at that jump end."""
import pickle,re,sys
d=pickle.load(open(sys.argv[1],'rb'))
log=d['log']
lastJ=None; rows=[]
for l in log:
    if l.startswith('J '):
        m=re.match(r'J (\d+) t=(\d+) .* lo=(-?\d+) hi=(-?\d+)',l); lastJ=(int(m.group(2)),int(m.group(3)))
    elif l.startswith('P2 '):
        m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|',l)
        t,a,lo,left=int(m.group(1)),int(m.group(2)),int(m.group(3)),m.group(4)
        long_=left.endswith('101')
        if lastJ is None: rows.append((t,long_,None,None)); continue
        rows.append((t,long_,t-lastJ[0],lastJ[1]-lo))
import collections
c=collections.Counter()
for t,lg,dt,dlo in rows:
    c[(lg, dt is None, dlo)]+=1
print(c)
mx=max((dt for t,lg,dt,dlo in rows if lg and dt is not None),default=None)
print('long P2s:',sum(1 for r in rows if r[1]),'max steps after jump end',mx)
print([ (t,dt,dlo) for t,lg,dt,dlo in rows if lg and (dlo is None or dlo==0)][:10])
