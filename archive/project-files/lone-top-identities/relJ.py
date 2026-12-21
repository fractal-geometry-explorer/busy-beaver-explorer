import sys; sys.path.insert(0,'.')
from ev import *
K=int(sys.argv[1]); W=W1(); logs=[]
for k in range(1,K+1):
    logs.append(derive_log(W)); W,_=predict(W)
def runs(lg):
    # list of (n, [J...]) for overflow runs, plus END (n,y)
    R=[];end=None;prev=None
    for kind,b,a,info in lg:
        if kind=='over':
            if R and R[-1][0]==b[0] and prev=='over_or_even': R[-1][1].append(info[1])
            else: R.append((b[0],[info[1]]))
            prev='over_or_even'
        elif kind=='even': pass
        elif kind in('tail','odd'): prev=None
        elif kind=='END': end=(a[0],info[0])
    return R,end
for k in range(1,K+1):
    R,end=runs(logs[k-1])
    print(k,[(n,len(J),J[-1]) for n,J in R], 'END',end)
