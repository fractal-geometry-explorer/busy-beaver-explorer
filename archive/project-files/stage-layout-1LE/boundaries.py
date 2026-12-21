import sys
sys.path.insert(0,'.')
import stage_trans_gen as g
g.LW['s']=(1,0,1)
def tr(cls, us):
    left=[0]+g.left_cells(us)
    # boundary positions: head position p such that the cell at p is a unit's 0 cell (p<=0)
    b=[0]; p=0
    for u in us: p-=len(g.LW[u])+1; b.append(p)
    right=([1 if cls=='D2' else 0]+g.DR if cls[0]=='D' else [1]+g.AR)+[0,0,0,1]*4
    L,R,st,pos=list(left),list(right),'D' if cls[0]=='D' else 'A',0
    out=[]
    for it in range(3000):
        if it and st=='A' and R[:3]==[0,1,1] and L[:1]==[0] and R[3:7]!=[0,0,1,1] and pos!=0:
            out.append(('EVENT',it,pos)); break
        if pos in b: out.append((it,b.index(pos),st,''.join(map(str,R[:3]))))
        w,d,s2=g.TR[(st,R[0])]
        if d=='L' and not L: out.append(('LEFTEND',st)); break
        R[0]=w
        if d=='R': L.insert(0,R.pop(0)); pos+=1
        else: R.insert(0,L.pop(0)); pos-=1
        st=s2
    return out
for cls in ('D2','D3','A'):
  for us in [('s',0,'s',0,1,1,1),(0,'s',0,'s',1,1,1),(2,'s',0,'s',1,1,1),(1,'s',0,'s',1,1,1)]:
    o=tr(cls,us); print(cls,''.join(map(str,us)),' '.join('%s:%s%s'%(x[1],x[2],x[3]) if isinstance(x[0],int) else str(x) for x in o))
