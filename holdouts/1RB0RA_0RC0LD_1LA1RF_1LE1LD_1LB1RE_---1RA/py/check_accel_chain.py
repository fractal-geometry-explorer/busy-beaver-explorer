"""Every configuration py/accel.py reports with chaining on is one of py/hybrid.py at the same step.
usage: python3 check_accel_chain.py LIMIT [MACHINE]"""
import sys, accel, hybrid
lim=int(float(sys.argv[1])); m=sys.argv[2] if len(sys.argv)>2 else accel.M48098
H={}
for t,c in hybrid.events(lim,machine=m):
    p=c.split()
    while p and p[-1].startswith('0'): p.pop()
    H[t]=' '.join(p)
n=bad=0
for t,s in accel.events(lim,m,chain=True):
    n+=1
    if H.get(t)!=s.rle(): bad+=1
print(n,'chained accel events,',bad,'not equal to a hybrid event;',len(H),'hybrid events')
