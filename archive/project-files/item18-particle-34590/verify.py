# independent check: run the dumped tape (state, head offset, cells) with a plain dict simulator, report halt step
import sys
M="1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE".split('_')
st,off=open(sys.argv[1]).readline().split(); cells=open(sys.argv[1]).read().split('\n')[1]
N=int(sys.argv[2])
tape=bytearray(len(cells)+4000000); base=2000000
for i,c in enumerate(cells): tape[base+i]=int(c)
h=base+int(off); q="ABCDEF".index(st)
tr=[[M[a][3*r:3*r+3] for r in (0,1)] for a in range(6)]
W=[[int(tr[a][r][0]) if tr[a][r][2]!='-' else 0 for r in (0,1)] for a in range(6)]
D=[[1 if tr[a][r][1]=='R' else -1 for r in (0,1)] for a in range(6)]
S=[[("ABCDEF".index(tr[a][r][2]) if tr[a][r][2]!='-' else -1) for r in (0,1)] for a in range(6)]
for k in range(N):
    r=tape[h]; s2=S[q][r]
    if s2<0: print('halt after',k,'steps; state',"ABCDEF"[q],'reads',r); sys.exit()
    tape[h]=W[q][r]; h+=D[q][r]; q=s2
print('no halt in',N)
