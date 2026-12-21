import sys; sys.path.insert(0,'.')
from logs import L
from law import runs
M=lambda n:(2*4**(n+1)-5)//3
for Np,lo,hi in ((69,60,164),(141,200,740)):
    X=4**Np; prev=None; res=[]
    for k,lg in enumerate(L,1):
        if k<lo or k>hi: continue
        idx=[i for i,e in enumerate(lg) if e[0]=='over' and e[1][0]==Np]
        if not idx: continue
        Js=[lg[i][3][1] for i in idx]; us=[X-J for J in Js]
        # marker right before the first overflow
        j=idx[0]-1
        while lg[j][0] in ('gap','inc'): j-=1
        kd,b,a,info=lg[j]
        y=b[1]
        if prev is not None:
            if kd=='odd': pred=4*y+10-3*prev[0]
            elif kd=='even': pred=4*y-3*prev[0]
            else: pred=None
            res.append((k,kd,b[0],'ok' if pred==us[0] else 'NO',len(us)))
        prev=us
    print(Np,res)
print('--- diagnostics')
for Np,lo,hi in ((69,60,130),):
    X=4**Np; prev=None
    for k,lg in enumerate(L,1):
        if k<lo or k>hi: continue
        idx=[i for i,e in enumerate(lg) if e[0]=='over' and e[1][0]==Np]
        if not idx: continue
        us=[X-lg[i][3][1] for i in idx]
        j=idx[0]-1
        while lg[j][0] in ('gap','inc'): j-=1
        kd,b,a,info=lg[j]
        if prev is not None:
            c=10 if kd=='odd' else 0
            need=us[0]+3*prev[0]-c
            print(k,kd,'b',b[0],'need/4',need/4,'M(b)-v',M(b[0])-b[1],'a',a[0],'M(a)-va',M(a[0])-a[1], 'first over b',lg[idx[0]][1][0], M(lg[idx[0]][1][0])-lg[idx[0]][1][1], 'info',lg[idx[0]][3][:1])
        prev=us
