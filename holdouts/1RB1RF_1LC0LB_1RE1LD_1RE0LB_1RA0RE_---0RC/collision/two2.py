import os; HERE = os.path.dirname(os.path.abspath(__file__))
import sys
sys.path.insert(0, HERE)
exec(open(os.path.join(HERE, 'two.py')).read().split('for j in range')[0])
def C(ds):
    ds=list(ds)
    for i,d in enumerate(ds):
        if d=='0': ds[i]='2'; return ds
        if d=='1': ds[i]='0'; return ds
        ds[i]='1'
    return ds
for j in range(1,8):
    for x in '01':
        res=set()
        for rest in ['00','01','02','10','11','12','20','21','22']:
            out=trip(['2']*j+[x]+list(rest)).split()
            n=j+1
            head=' '.join(out[:n]); tl=out[n:n+2]
            act='id' if tl==list(rest) else ('C' if tl==C(rest)[:2] else 'other:'+' '.join(tl)+'<-'+rest)
            res.add((head,act))
        print('2^%d %s ->'%(j,x),res)
