"""Follow the exact digit model from blank tape; log every merge (digit count drop or exotic wall birth):
the wall y before the merging digit, K(y,x), and the right neighbour z (shape, run).  usage: watch.py START SWEEPS"""
import sys; sys.path.insert(0,'/mnt/project-files/wc4-merger')
from trace import SP, D
from collections import Counter
PH={'S0':0,'S1':1,'S2':2,'S3':3}
start=int(float(sys.argv[1])); N=int(float(sys.argv[2]))
last=None
for step,cells in D.direct_samples(SP,start): last=(step,cells)
a=SP.parse_cells(last[1]); st=(a[0],list(a[1]),a[2],a[3]); T=last[0]
ub=Counter(); ev=Counter()
for i in range(N):
    r=SP.sweep(st)
    if r[0]!='ok': print('STOP',i,T,r[0],D.show(st)); break
    new=r[1]
    old_ex={j for j,(w,_) in enumerate(st[1]) if w not in PH and w!='S'}
    for j,(w,k) in enumerate(new[1]):
        if w=='U' and not (j<len(st[1]) and st[1][j][0]=='U'):
            z=new[1][j+1] if j+1<len(new[1]) else ('last',new[2])
            ub[(z[0],min(z[1],9))]+=1
            print('Ubirth',i,T,'z=',z,'|',D.show(new)[:300],flush=True)
    if len(new[1])<len(st[1]): ev['merge-drop']+=1
    if any(w not in PH and w!='S' for w,_ in new[1]) and not old_ex: ev['exotic-birth']+=1
    st,T=new,T+r[2]
print('end',N,T,D.show(st)[:300]); print('U births by z:',dict(ub)); print(dict(ev))
