import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
tl=eval(sys.argv[1])
cells=[0,1]*4+[1,1]+tail_cells(tl)+[0]*40
pos=8; st=1; front=None; mx=pos; cr=Counter(); n=0; t0=0
while True:
    a=cells[pos]
    if st==5 and a==1: print('halt',n); break
    t=T[(st,a)]; cells[pos]=t[0]; np=pos+t[1]; st=t[2]; n+=1
    cr[min(pos,np)]+=1; pos=np; mx=max(mx,pos)
    if front is None and mx-pos>=4: front=pos; cr=Counter(); t0=n
    if front is not None and pos<front:
        m=max(cr.values()) if cr else 0
        if m>=10: print('interval',t0,n,'max',m,'at',[k for k,v in cr.items() if v==m], 'front',front)
        front=pos; cr=Counter(); t0=n
    if pos<0: print('exit',n); break
