"""Decompose an event run into glue steps and maximal nested events (outermost first)."""
import sys
from evf import T, cellsR, S, parse
def trace(q,t,l,bl,pad=60,fuel=10**6):
    R=cellsR(l,bl); left=[1,0]+[1]*(t-1); tape=left+R+[0]*pad
    pos=len(left); tr=[]
    while len(tr)<fuel:
        tr.append((pos,q,tape[:]))
        a=tape[pos]; x=T[(q,a)]
        if x is None: tr.append((None,'HALT',tape[:])); break
        tape[pos]=x[0]; pos+=x[1]; q=x[2]
        if pos==0: tr.append((pos,q,tape[:])); break
    return tr
def nested(tr, s0, e0, base):
    """maximal nested events inside steps [s0,e0) whose token 0 is right of base."""
    out=[]; s=s0
    while s<e0:
        pos,q,tape=tr[s]
        found=None
        if pos is not None and pos>base+1:
            for t1 in (1,2):
                z=pos-t1   # token 0 cell
                if z<=base: continue
                if tape[z]==0 and tape[z-1]==1 and all(tape[z+1:pos]) and tape[pos]==1:
                    # find end: first time > s with position < z
                    e=s+1
                    while e<len(tr) and tr[e][0] is not None and tr[e][0]>=z: e+=1
                    if e<len(tr) and tr[e][0] is not None and e<=e0 and e-s>1:
                        found=(t1,z,e); break
        if found:
            t1,z,e=found
            l1,bl1=parse(tape[pos:])
            out.append((s,e,S[q],t1,l1,bl1,z))
            s=e
        else: s+=1
    return out
if __name__=='__main__':
    q='ABCDEF'.index(sys.argv[1]); t=int(sys.argv[2]); l=int(sys.argv[3]); bl=eval(sys.argv[4])
    tr=trace(q,t,l,bl)
    ev=nested(tr,1,len(tr)-1,1)
    print('total steps',len(tr)-1,'final',tr[-1][1])
    prev=0
    for (s,e,qq,t1,l1,bl1,z) in ev:
        print(' glue',s-prev,' nested at cell',z,'F(%s,%d,%d,%s)'%(qq,t1,l1,bl1),'steps',e-s,'-> state',tr[e][1])
        prev=e
    print(' glue',len(tr)-1-prev)
