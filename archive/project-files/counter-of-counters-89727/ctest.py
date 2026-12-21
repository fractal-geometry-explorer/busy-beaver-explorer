from sim import *
from gm import groups, fmt
import sys
def cv(P,Q):
    if Q%3==0: return '01'*P+'010010'*(Q//3)
    return '01'*P+'0'+'010010'*(Q//3)+'010'
def runcells(left, right, st, steps, every=1):
    m=TM(st)
    base=m.p-len(left)
    for i,ch in enumerate(left): m.tape[base+i]=int(ch)
    for i,ch in enumerate(right): m.tape[m.p+i]=int(ch)
    m.lo=base; m.hi=m.p+len(right)
    lastdir=0; cnt=0
    while m.n<steps:
        p0=m.p; s0=m.st
        if not m.step(): print('HALT',m.n); return m
        d=m.p-p0
        if d!=lastdir and lastdir!=0:
            cnt+=1
            if cnt%every==0:
                print(m.n, 'turn', 'R->L' if d<0 else 'L->R', s0, p0-base, ''.join(map(str,m.tape[p0-24:p0])),'|',''.join(map(str,m.tape[p0:p0+24])))
        lastdir=d
    return m
if __name__=='__main__':
    left=sys.argv[1].replace(' ',''); right=eval(sys.argv[2]); runcells(left,right,sys.argv[3],int(sys.argv[4]))
