"""Between consecutive standard states (walls S0..S3 only, after the left-end [0]S), print where the list of
neighbour invariants (K, Delta) changed, with the states.  usage: pairs.py START_STEPS SWEEPS OUT.pkl"""
import sys, pickle
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py')
import digits as D
from events_lib import *
def std(d): return d[0]==('S',0) and all(w in PH for w,_ in d[1:])
def inv(st):
    d=st[1][1:]
    return [(K(d[i],d[i+1]),Dl(d[i],d[i+1])) for i in range(len(d)-1)]
sp=D.SPEC
last=None
for step,cells in D.direct_samples(sp,int(float(sys.argv[1]))): last=(step,cells)
a=sp.parse_cells(last[1]); st=(a[0],list(a[1]),a[2],a[3])
prev=(0,st) if std(st[1]) else None
out=[]
for i in range(int(float(sys.argv[2]))):
    r=sp.sweep(st)
    if r[0]!='ok': print('STOP',i,r[0]); break
    st=r[1]
    if std(st[1]):
        if prev is not None and (len(st[1])!=len(prev[1][1]) or inv(st)!=inv(prev[1])):
            out.append((prev[0],prev[1],i,st))
        prev=(i,st)
pickle.dump(out,open(sys.argv[3],'wb'))
print(len(out),'changes')
