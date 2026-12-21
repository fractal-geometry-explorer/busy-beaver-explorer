W={(0,0):(1,1,1),(0,1):(0,1,4),(1,0):(1,-1,2),(1,1):None,(2,0):(0,1,0),(2,1):(0,-1,3),(3,0):(1,-1,2),(3,1):(1,-1,3),(4,0):(1,1,5),(4,1):(0,-1,0),(5,0):(1,1,2),(5,1):(1,1,4)}
S="ABCDEF"
def run(cells,p,s,stop,maxs=10000):
    t=dict(enumerate(cells)); n=0; trace=[]
    while n<maxs:
        if stop(p,s,t): return p,s,t,n
        x=t.get(p,0); tr=W[(s,x)]
        if tr is None: return p,'HALT',t,n
        t[p]=tr[0]; p+=tr[1]; s=tr[2]; n+=1
    return p,'MAX',t,n
def show(t,a,b): return ''.join(str(t.get(i,0)) for i in range(a,b))
# right sweep: F at start of block k, followed by 1110 x3
for k in range(0,10):
    cells=[1]*k+[0]+[1,1,1,0]*4
    end=k+1
    p,s,t,n=run(cells,0,5,lambda p,s,t: p>=end+8 or p<0)
    print(k, 'exit p',p-end,S[s] if isinstance(s,int) else s,'steps',n, show(t,0,end+8))
print('---')
def blocks_of(t,a,b):
    s=show(t,a,b); return s
for pat in [[3,1,3,3],[3,5,3,3],[3,3,3]]:
    cells=[]
    for k in pat: cells+= [1]*k+[0]
    cells+=[1,1,1,0]*3
    end=len(cells)-8
    p,s,t,n=run(cells,0,5,lambda p,s,t: p>=end)
    print(pat,'after right sweep', show(t,0,len(cells)), S[s])
