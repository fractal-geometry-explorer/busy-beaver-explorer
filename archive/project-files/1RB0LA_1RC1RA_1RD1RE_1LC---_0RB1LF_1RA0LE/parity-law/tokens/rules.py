# local macro rules by concrete simulation with padding; abstraction by classes
from macro import *
PADL=[6,10]; PADR=[(3,6),(5,6),(1,None)]
def local_rule(typ,c,g,Ltop,Rtop,blankL=False,endR=False):
    """Ltop: nearest closed blocks (far->near). Rtop: nearest chains (near->far).
    blankL: nothing left of Ltop. endR: Rtop's last chain is the last (its z must be None)."""
    L=(list(Ltop) if blankL else PADL+list(Ltop))
    R=(list(Rtop) if endR else list(Rtop)+PADR)
    cfg=(typ,L,c,g,R)
    try:
        nxt,k=step(cfg)
    except Bad as e:
        return ('BAD',str(e))
    if isinstance(nxt,str): return (nxt,)
    t2,L2,c2,g2,R2=nxt
    # how much of padding survived
    if not blankL:
        if L2[:len(PADL)]!=PADL: return ('NEEDL',)
        Lnew=L2[len(PADL):]
    else: Lnew=L2
    if not endR:
        if R2[len(R2)-len(PADR):]!=PADR: return ('NEEDR',)
        Rnew=R2[:len(R2)-len(PADR)]
    else: Rnew=R2
    return ('OK',t2,c2,g2,Lnew,Rnew,k)
if __name__=='__main__':
    print(local_rule('D',5,3,[2],[(3,10)]))
    print(local_rule('D',6,3,[2,6],[(3,10)]))
    print(local_rule('S',1,0,[6],[(3,2),(11,2)]))
