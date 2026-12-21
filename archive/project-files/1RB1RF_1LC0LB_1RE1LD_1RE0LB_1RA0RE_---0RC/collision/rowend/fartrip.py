exec(open('exact.py').read())
import itertools
BW=['0011','0001','0111']  # values 0,1,2 (window t-digit coding)
V={'2*':0,'1*':1,'[0111]':2}
def far(X):
    s=show(X).split(); i=3
    while s[i].startswith('1'): i+=1
    return s[i:]
rows=[]
for B in itertools.product(range(3),repeat=4):
    X=[int(c) for c in '110001000101'+'1001'*3+'1011'+''.join(BW[d] for d in B)+'0110'*6]
    f0=far(X)
    for n in range(20):
        r=sendx(4,X); X=r[1]
        f=far(X)
        if f!=f0: break
    # continue a few more trips to see if transients resolve? record immediate
    rest=f[1:]
    Bn=[V.get(t,t) for t in rest if t!='[0110]']
    z=sum(1 for t in rest if t=='[0110]')
    rows.append((B,Bn,z-6))
for B,Bn,dz in rows: print(''.join(map(str,B)),'->',''.join(map(str,Bn)) if all(isinstance(x,int) for x in Bn) else Bn,'dZ',dz)
