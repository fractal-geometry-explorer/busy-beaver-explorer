import sys
sys.setrecursionlimit(10000)
pend={}   # level -> (o, a, b, size)
LOG=[]
DOLOG=[True]
CALLS=[0]
def fill(g, lvl, depth=0):
    """fill a gap of g zeros at this level; returns (z, owed of the cut leaf)"""
    pos=0
    CALLS[0]+=1
    if CALLS[0]>2_000_000: raise RuntimeError("too many calls")
    p=pend.pop(lvl,None)
    leaf=None
    if p and p[1]>0:
        o,a,b,s=p
        if o+6*a+6<=g:
            pos=o+6*a
            DOLOG[0] and LOG.append((depth,'pend-finish',a,b,g))
            z1,ow=fill(2*s-4,lvl+1,depth+1) if 2*s-4>0 else (0,0)
            d=ow if z1==6 else 0
            f=3*a+b+2-d; pos+=10; leaf=(f,0,f)
        else:
            z=6+((g-o)%6); k=(g-o-z)//6
            pend[lvl]=(z-4,a-k-(z-4),b+3*k+z,s)
            DOLOG[0] and LOG.append((depth,'pend-cut',a,b,g))
            return z,a-k
    else:
        leaf=(1,0,1)
    while True:
        f,b,s=leaf
        if f<=0: raise RuntimeError('leaf %d'%f)
        if pos+6*f+6<=g:
            pos+=6*f
            DOLOG[0] and LOG.append((depth,'finish',f,b,g))
            z1,ow=fill(2*s-4,lvl+1,depth+1) if 2*s-4>0 else (0,0)
            d=ow if z1==6 else 0
            leaf=(3*f+b+2-d,0,3*f+b+2-d); pos+=10
        else:
            z=6+((g-pos)%6); k=(g-pos-z)//6
            pend[lvl]=(z-4,f-k-(z-4),b+3*k+z,s)
            DOLOG[0] and LOG.append((depth,'cut',f,b,g))
            return z,f-k
# test: canonical chain in a big gap
z,ow=fill(10**7,1)
print([x[2] for x in LOG if x[0]==0])
pend.clear(); LOG.clear(); DOLOG[0]=False
real=[2,3,11,30,75,225,677,1783,5351,13413,40241,120725,362177,1086533,3259601,9778805,29336417,88009253,264027761,792083285,2376249857,7128749573,21386248721,64158746165,192476238497,577428715493,1732286146481]
for start in range(0,8):
    pend.clear(); CALLS[0]=0
    A=real[start]; out=[A]
    for i in range(len(real)-start-1):
        try: z,ow=fill(2*A+2,1)
        except RuntimeError as ex: print('  stop at A=%d:'%A, ex); break
        d=ow if z==6 else 0
        A=3*A+2-d; out.append(A)
    good=sum(1 for x,y in zip(out,real[start:]) if x==y)
    print('start A=%d: %d of %d match; first miss at'%(real[start],good,len(out)), next(((x,y) for x,y in zip(out,real[start:]) if x!=y),None))
