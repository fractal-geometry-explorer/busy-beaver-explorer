import sys
T={(0,0):(1,1,1),(0,1):(0,1,0),(1,0):(1,-1,2),(1,1):(0,1,4),(2,0):(0,-1,3),(2,1):(0,-1,1),
   (3,0):(1,-1,0),(3,1):(1,-1,5),(4,0):(1,1,0),(4,1):(0,-1,5),(5,0):(1,-1,2),(5,1):None}
def runs(w):
    out=[];i=0
    while i<len(w) and w[i]==0: i+=1
    while i<len(w):
        j=i
        while j+1<len(w) and w[j+1]!=w[j]: j+=1
        out.append(j-i+1); i=j+1
    return out
def first(w):
    i=0
    while w[i]==0: i+=1
    j=i
    while j+1<len(w) and w[j+1]!=w[j]: j+=1
    return i,j
def returns(n,K,PAD=400,M=150,verbose=False):
    # r0: n cells starting with 1 at position PAD; r1 starts with r0's last value
    w=[0]*PAD+[(1+i)%2 for i in range(n)]
    last=w[-1]
    w+= [(last+i)%2 for i in range(2000)]
    out=[]
    for k in range(K):
        p,e=first(w)
        start=min(e+M,len(w)-5)
        h=start; q=1 if w[h]==0 else 2
        mn=e-p+1; bad=False; turns=0
        while True:
            b=w[h]; tr=T[(q,b)]
            if tr is None: return out+[('halt',)]
            x,d,q2=tr; w[h]=x; h+=d; q=q2
            if h>start: break
            if h<5: return out+[('edge',)]
            p2,e2=first(w)
            if h==p2 and q<=1: bad=True
            mn=min(mn,e2-p2+1)
        p,e=first(w)
        out.append((e-p+1,mn,bad,runs(w[:e+M])[:3]))
    return out
for n in range(1,25):
    o=returns(n,30)
    print(n,[x[0] for x in o][:30],'min',min(x[1] for x in o if len(x)>1),'bad',any(x[2] for x in o if len(x)>2))
