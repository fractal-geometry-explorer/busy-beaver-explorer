import sys
sys.setrecursionlimit(1000000)
# nodes: 0 = empty; terminals 1,2,3 = A,D,F ; concat nodes id>=4 -> (l,r,len)
NODES=[None,('A',),('D',),('F',)]
LEN=[0,1,1,1]
CNT=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]   # counts A,D,F
INT={}
TERM={'A':1,'D':2,'F':3}
def cat(a,b):
    if a==0: return b
    if b==0: return a
    k=(a,b); i=INT.get(k)
    if i is None:
        i=len(NODES); NODES.append(k); LEN.append(LEN[a]+LEN[b]); INT[k]=i
        CNT.append(tuple(x+y for x,y in zip(CNT[a],CNT[b])))
    return i
# tau: (state, sym) -> (out node, newstate)
TAU={(0,1):(0,0),(0,2):(3,0),(0,3):(1,1),(1,1):(2,1),(1,2):(1,1),(1,3):(3,0)}
def run(maxk):
    u=3
    for k in range(maxk):
        memo={}
        def T(x,q):
            if x<=3: return TAU[(q,x)]
            r=memo.get((x,q))
            if r is None:
                l,rr=NODES[x]
                a,q1=T(l,q); b,q2=T(rr,q1); r=(cat(a,b),q2); memo[(x,q)]=r
            return r
        w = cat(u,u) if CNT[u][2]%2 else u
        u,q=T(w,0); assert q==0
        print(k+1,'len',LEN[u],'memo',len(memo),'nodes',len(NODES),flush=True)
run(int(sys.argv[1]))
