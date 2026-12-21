import sys
from jump import *
from lib import epochs
E=epochs(sys.argv[1])
for i,(t,n,R) in enumerate(E):
    if n%3!=1 or n<10: continue
    B=n+3; m=(n-1)//3-2
    o=seg('0'+'1'*n+R,0,0,'F',B,1)
    if o[0]=='EV' and o[2]=='F': o=seg(o[5],int(o[4]),int(o[3]),'F',B,1)
    if o[0]!='EV' or o[2]!='D': print(t,n,'first event',o[:3]); continue
    X=Cfg(o[5],int(o[4]))
    digits,why=probe(X,B,B+8)
    z=readz(X,digits); cb=sum(map(dbits,digits))
    nxt=E[i+1][1] if i+1<len(E) else None
    room=2**cb-z if z is not None else None
    pred='Z first' if room is not None and room<=2**m else 'L first'
    print(f"{t:>12} n={n:3d} L-events={2**m:>10} Z={''.join(d[0] for d in digits):>14} z={z} cap=2^{cb} room={room} -> {pred}; next n={nxt}")
