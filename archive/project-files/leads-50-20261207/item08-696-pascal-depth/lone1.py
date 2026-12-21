# Lead 8 check: is "no lone 1 before the turn" closed under one round trip?  (trip map = py/trip_model.py, machine-validated)
import itertools
from trip_model import trip
def iso_before_Q(c,start=1):
    q=(c+'00').find('00')
    return any(c[i-1:i+2]=='010' for i in range(max(start,1),q+1))
def nxt(c):
    out=trip(c)
    if out=='HALT': return 'HALT'
    return '0'+''.join(map(str,out))+c[len(out):]
for n in range(6,19):
    found=None
    for bits in itertools.product('01',repeat=n-1):
        c='0'+''.join(bits)+'00'
        if iso_before_Q(c): continue
        d=nxt(c)
        if d=='HALT' or iso_before_Q(d,start=3):
            found=(c,d); break
    if found: print(n,found); break
