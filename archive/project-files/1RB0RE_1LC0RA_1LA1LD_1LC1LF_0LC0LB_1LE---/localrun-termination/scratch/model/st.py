import sys
from evf import T, cellsR, S
def show(q,t,l,bl,maxn=400):
    R=cellsR(l,bl); left=[1,0]+[1]*(t-1); tape=left+R+[0]*12
    pos=len(left); n=0
    while n<maxn:
        line=''.join(('%s' % S[q]) if i==pos else '.#'[c] for i,c in enumerate(tape))
        print('%4d %s'%(n,line))
        tr=T[(q,tape[pos])]
        if tr is None: print('HALT'); return
        tape[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
        if pos==0: print('%4d exit %s'%(n,S[q])); print('     '+''.join('.#'[c] for c in tape)); return
q='ABCDEF'.index(sys.argv[1]); show(q,int(sys.argv[2]),int(sys.argv[3]),eval(sys.argv[4]))
