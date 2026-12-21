import sys
W=[[1,1],[1,1],[1,0],[1,0],[0,1],[0,0]]; MV=[[1,-1],[-1,1],[-1,-1],[-1,1],[1,1],[0,1]]; NQ=[[1,2],[0,3],[0,0],[3,4],[5,1],[-1,2]]
f=sys.argv[1]; e=int(sys.argv[2]); last=int(sys.argv[3])
T=set()
for l in open(f):
    if l.startswith('tape '): T=set(map(int,l.split()[2:]))
tape={x:1 for x in T}
cnt=0; steps=0; h=e; q=1
while True:
    b=tape.get(h,0); nq=NQ[q][b]
    if nq<0: print('HALT'); break
    tape[h]=W[q][b]; h+=MV[q][b]; q=nq; steps+=1
    if h>last: print('excursions %d steps %d leaves in %s'%(cnt,steps,'ABCDEF'[q])); break
    if h<e:
        assert q==0, q; cnt+=1; h=e; q=1
