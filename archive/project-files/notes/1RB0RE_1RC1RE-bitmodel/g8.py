D={'X':('P','X'),'P':('X','Y'),'Y':('X','Q'),'Q':('Y','Y')}; INV={'X':1,'P':1,'Y':0,'Q':0}
def g(w):
    s='X'; out=[0]; st=['X']
    for b in w[1:]:
        out.append(b^INV[s]); s=D[s][b]; st.append(s)
    return out+([1,0] if s=='P' else [1,1,0]), st
w=[int(c) for c in open('w0.txt').read().strip()]
import sys
N=int(sys.argv[1]); lo=int(sys.argv[2])
for t in range(N):
    n=len(w); # background anchored at the end: last five bits 0 0 1 1 0 -> index n-1 is '0' = phase 0 of (0,0,1,1)... w[n-1]=0,w[n-2]=1,w[n-3]=1,w[n-4]=0,w[n-5]=0
    bg=[[0,1,1,0][(n-1-j)%4] for j in range(n)]
    nw,st=g(w)
    if t>=lo: print('%4d '%t+''.join('.' if w[j]==bg[j] else '#' for j in range(n))[:230])
    w=nw
