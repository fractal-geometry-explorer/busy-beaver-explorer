import sys,os; sys.path.insert(0,'.')
from logs import L
def f(x):
    if not isinstance(x,int): return x
    if abs(x)<10**9: return x
    k=(abs(x).bit_length()-1)//2
    return 'Q%d*%.4f'%(k, x/4**k) if k<480 else 'Q%d*~'%k
Np=int(sys.argv[1])
for k in map(int,sys.argv[2:]):
    lg=L[k-1]; idx=[i for i,e in enumerate(lg) if e[0]=='over' and e[1][0]==Np]
    if not idx: print(k,'none'); continue
    print('round',k)
    for j in list(range(max(0,idx[0]-3),idx[0]+1))+['..']+list(range(idx[-1],min(len(lg),idx[-1]+4))):
        if j=='..': print('   ...'); continue
        kd,b,a,info=lg[j]
        g=lambda t: tuple(f(x) for x in t) if isinstance(t,tuple) else f(t)
        print('  ',kd,g(b),g(a),g(info))
