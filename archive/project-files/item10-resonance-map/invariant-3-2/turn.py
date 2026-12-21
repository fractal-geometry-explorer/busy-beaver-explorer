W=[[1,0],[1,-1],[0,0],[1,1],[1,0],[1,1]]; M=[[1,1],[-1,0],[1,-1],[-1,-1],[1,-1],[1,1]]; NX=[[1,4],[2,-1],[0,3],[2,3],[5,0],[2,4]]
def turn(U, pad=8):
    t=list(U)+['R']*pad; p=0; s=5; n=0; maxp=0
    while True:
        if p<0: return 'left'
        x=t[p]
        if x=='R': return 'reads R at %d'%p
        nx=NX[s][x]
        if nx<0: return 'halt'
        t[p]=W[s][x]; p+=M[s][x]; s=nx; n+=1; maxp=max(maxp,p)
        if p==0 and s==3: return n, t[:len(U)], maxp
for U in ([1,1,0,1,1,1,0,1,1,1,0], [1,1,0,1,1,0,0,1], [1,1,0,1,0,0,1], [1,1,0,0,0,1]):
    print(U, turn(U))
