import sys
from lev import run
N=int(float(sys.argv[1]))
arr,ds=run(N)
for k in sorted(arr):
    v=[x[2] for x in arr[k]]; n=len(v); found=None
    for p in range(1,n//3+1):
        # find smallest p with v[i]==v[i+p] for the last 2p+... entries; find transient start
        if all(v[i]==v[i+p] for i in range(n-2*p-1, n-p)):
            # transient: first index from which periodic
            i=n-p-1
            while i>=0 and v[i]==v[i+p]: i-=1
            found=(p,i+1); break
    odd = sum(x%2 for x in v[-found[0]:]) if found else None
    print(k,"arrivals",n,"period,transient",found,"odd in period",odd, "max",max(v[-50:]))
