import sys
W=[[1,1],[1,1],[1,0],[1,0],[0,1],[0,0]]; MV=[[1,-1],[-1,1],[-1,-1],[-1,1],[1,1],[0,1]]; NQ=[[1,2],[0,3],[0,0],[3,4],[5,1],[-1,2]]
f=sys.argv[1]; e=int(sys.argv[2]); n=int(sys.argv[3])
T=set()
for l in open(f):
    if l.startswith('tape '): T=set(map(int,l.split()[2:]))
tape={x:1 for x in T}
for i in range(n):
    old=dict(tape); h=e; q=1; mx=h; st=0
    while h>=e:
        b=tape.get(h,0); nq=NQ[q][b]; tape[h]=W[q][b]; h+=MV[q][b]; q=nq; mx=max(mx,h); st+=1
    ch=[x-e for x in set(tape)|set(old) if tape.get(x,0)!=old.get(x,0)]
    print(i, 'ret', 'ABCDEF'[q], 'depth', mx-e, 'steps', st, 'changed', sorted(ch))
