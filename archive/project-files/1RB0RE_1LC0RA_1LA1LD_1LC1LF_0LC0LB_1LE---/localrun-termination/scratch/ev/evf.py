"""Event function F(q, t, R): tape  ...1 | 0 1^(t-1) q> R(ℓ,blocks)  ; run until the head moves left of the 0.
R = 1^ℓ 0 1^b1 0 1^b2 ...  (ℓ>=1: the head cell is the token's last 1).  Returns (q', ℓ', blocks') of the new R
which starts at the cell left of the 0 (a 1), or 'HALT', and steps, max reach beyond the last 1 of R."""
import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T
S='ABCDEF'
def cellsR(l,bl):
    c=[1]*l
    for b in bl: c+=[0]+[1]*b
    return c
def parse(c):
    i=0;l=0
    while i<len(c) and c[i]==1: l+=1;i+=1
    bl=[]
    while i<len(c):
        if c[i]==0: bl.append(0)
        else: bl[-1]+=1
        i+=1
    while bl and bl[-1]==0: bl.pop()
    return l,bl
def F(q,t,l,bl,fuel=10**6,pad=40):
    R=cellsR(l,bl)
    left=[1,0]+[1]*(t-1)          # cell left of the token, then token cells before the head
    tape=left+R+[0]*pad
    pos=len(left); end=len(tape)-pad-1
    while end>=0 and tape[end]==0: end-=1
    mx=pos; n=0
    while n<fuel:
        a=tape[pos]; tr=T[(q,a)]
        if tr is None: return ('HALT',n,mx-end)
        tape[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1; mx=max(mx,pos)
        if pos>=len(tape)-1: return ('RIGHT',n,mx-end)
        if pos==0:
            l2,bl2=parse(tape[0:])
            return ((S[q],l2,bl2),n,mx-end)
    return ('FUEL',n,0)
if __name__=='__main__':
    q='ABCDEF'.index(sys.argv[1]); t=int(sys.argv[2]); l=int(sys.argv[3]); bl=eval(sys.argv[4])
    print(F(q,t,l,bl))
