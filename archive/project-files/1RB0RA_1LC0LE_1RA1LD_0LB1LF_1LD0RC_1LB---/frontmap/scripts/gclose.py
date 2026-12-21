import sys
sys.path.insert(0,'.')
from gadget import step
import lstep3 as S
K=int(sys.argv[1])
def trim(suf):
    # split into levels respecting Q groups, keep the last K
    grp=[];j=0
    while j<len(suf):
        w=S.width(suf,j); grp.append(suf[j:j+w]); j+=w
    return [x for g in grp[-K:] for x in g]
work=[([(0,6),(2,2),(2,2)],(3,'10111111'))]; shapes={}
while work:
    suf,tail=work.pop(); suf=trim(suf); k0=S.lbits(suf,tail)
    if k0 in shapes: continue
    shapes[k0]=(suf,tail); outs=[]
    frontier=[(suf,tail,'')]; seen=set()
    while frontier:
        s,t,p=frontier.pop(); key=S.lbits(s,t)
        if key in seen: continue
        seen.add(key)
        for inp in 'CB':
            res=[step(s,t,inp,left) for left in (8,13,60)]
            if res[0] is None: continue
            if any(r[0] in ('HALT','MISMATCH') for r in res): print('PROBLEM',res); sys.exit()
            if res[0][0]=='TM':
                bits={S.lbits(r[3],r[4]) for r in res}
                lefts=[(r[1],r[2]) for r in res]
                outs.append((p+inp,res[2][3],res[2][4],len(bits),lefts))
                work.append((res[2][3],res[2][4])); continue
            frontier.append((res[0][3],res[0][4],p+inp))
    print('SHAPE',suf,tail,'states',len(seen))
    for o in outs: print('   ',o)
print('closure',len(shapes))
