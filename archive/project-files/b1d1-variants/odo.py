"""Odometer-law checker: for a machine and a DeepMind-style odometer encoding, compute each macro rule by symbolic
simulation and the transitions it uses.  Stack side = 'left' in the (possibly mirrored) machine."""
import itertools, sys
def parse(m, mirror=False):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in (0,1):
            t=row[3*s:3*s+3]
            if t[0]=='-': T[(q,s)]=None
            else:
                d=t[1]
                if mirror: d='L' if d=='R' else 'R'
                T[(q,s)]=(int(t[0]),d,ord(t[2])-65)
    return T
WORD={'L0':[0,0,1,0],'L1':[1,0,1,0],'L2':[1,1,0]}
BASE=[1]
def run(T, st, left, head, right, targets, maxn=2000):
    """left/right: lists nearest-first; 'S' = unknown stack rest (left), 'W' = unknown stream rest (right),
    'Z' = infinite blank (left).  targets(st,left,head,right) -> result or None.  Returns (result, used, n)."""
    used=[]; n=0
    while n<maxn:
        r=targets(st,left,head,right,n)
        if r is not None: return r,used,n
        if head in ('S','W'): return ('reads',head),used,n
        tr=T[(st,head)]
        used.append((st,head))
        if tr is None: return ('halt',),used,n
        w,d,ns=tr
        if d=='R':
            left=[w]+left
            head=right[0]; right=right[1:]
            if head=='W': right=['W']
        else:
            if left[0]=='Z': nh=0; left=left
            else: nh=left[0]; left=left[1:]
            right=[w]+right; head=nh
        st=ns; n+=1
    return ('timeout',),used,n
def mk_targets(qR,pR,qL,pL,stk_tail,allow_L=True):
    """recognise cfg_R(t::l | l, w) and cfg_L(l, w) where the stack tail is stk_tail (a list ending in S or Z)."""
    def tg(st,left,head,right,n):
        if n==0: return None
        if st==qR and right and right[-1]=='W' and head!='S':
            # stack side must be pR + word(s) + tail
            if left[:len(pR)]==pR:
                rest=left[len(pR):]
                if rest==stk_tail: return ('R',[],[head]+right[:-1])
                for t,wd in WORD.items():
                    if rest==wd+stk_tail: return ('R',[t],[head]+right[:-1])
        if st==qL and allow_L and right[:len(pL)]==pL and right[-1]=='W':
            if [head]+left==stk_tail or (head=='S' and left==[] ) :
                return ('L',[],right[len(pL):-1])
            for t,wd in WORD.items():
                pass
        return None
    return tg
def rules(m, mirror, qR, pR, qL, pL, maxlen=6):
    T=parse(m,mirror)
    out={}
    # R rules: stream prefixes, shortest decisive
    pend=[[0],[1]]
    while pend:
        p=pend.pop(0)
        left=pR+['S']; res,used,n=run(T,qR,left,p[0],p[1:]+['W'],mk_targets(qR,pR,qL,pL,['S']))
        if res[0]=='reads' and res[1]=='W' and len(p)<maxlen:
            pend+= [p+[0],p+[1]]; continue
        out['R:'+''.join(map(str,p))]=(res,used,n)
    for t,wd in WORD.items():
        # cfg_L(t::l, r): head on wd[0], left = wd[1:]+S, right = pL + W
        res,used,n=run(T,qL,wd[1:]+['S'],wd[0],pL+['W'],mk_targets(qR,pR,qL,pL,['S']))
        out['L:'+t]=(res,used,n)
    # L on empty stack: head on BASE[0], left = BASE[1:]+Z
    res,used,n=run(T,qL,BASE[1:]+['Z'],BASE[0],pL+['W'],mk_targets(qR,pR,qL,pL,BASE+['Z']))
    out['L:[]']=(res,used,n)
    return out
def fmt(res):
    if res[0]=='R': return 'R push %s, stream %s'%(res[1][0] if res[1] else '-', ''.join(map(str,res[2])) or "''")
    if res[0]=='L': return 'L pop, prepend %s'%(''.join(map(str,res[2])) or "''")
    return ' '.join(map(str,res))
if __name__=='__main__':
    pass
