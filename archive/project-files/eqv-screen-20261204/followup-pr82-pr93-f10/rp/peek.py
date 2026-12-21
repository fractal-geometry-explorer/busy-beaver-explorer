import sys
sys.path.insert(0,'.')
from walker import Walker
from loadfs import load,to_stacks
SRC='1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---'
Lr,Rr,mode=load('/tmp/p93dump.txt',30); L,R,side,q=to_stacks(Lr,Rr,mode)
w=Walker(SRC,L,0,R,ord(q)-65); w.cur=w.pop(side)
def fmt(st,k):
    return ' '.join(('%s^%d'%(''.join(map(str,x)) if len(x)<30 else 'w%d'%len(x),n)) for x,n in st[-k:][::-1])
for i in range(int(sys.argv[1])):
    w.run(maxiter=int(sys.argv[2]))
    print(w.nstep,chr(65+w.q),w.cur,'| L:',fmt(w.S[0],12),'| R:',fmt(w.S[1],6))
