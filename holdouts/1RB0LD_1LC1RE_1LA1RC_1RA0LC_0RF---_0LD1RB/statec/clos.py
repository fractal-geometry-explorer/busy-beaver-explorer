from collections import Counter
QI=[[(1,1,0),(4,1,0)],[(2,1,1),(1,1,0)],[(0,1,0),(3,0,1)],[(2,1,0),(1,0,1)],[(5,0,0),None],[(3,0,1),(0,1,0)]]
S='ABCDEF'
NW=300
def run(s,K,left,maxsteps=10**6):
    L=len(K); tp=K*NW; h=0 if left else len(tp)-1; q=s; st=0; lo=hi=h
    while 0<=h<len(tp):
        tr=QI[q][tp[h]]
        if tr is None: return ('HALT',)
        q2,w,mr=tr; tp[h]=w; h+=1 if mr else -1; q=q2; st+=1; lo=min(lo,h); hi=max(hi,h)
        if st>maxsteps: return ('LOOP',)
    side='L' if h<0 else 'R'
    if (side=='R')==left:  # traversal
        mid=[tuple(tp[i*L:(i+1)*L]) for i in range(NW//3,2*NW//3)]
        c=Counter(mid)
        if len(c)!=1: return ('TRAV-nonuniform',S[q],c.most_common(2))
        newK=list(mid[0])
        # canonical rotation? keep alignment relative to word boundary
        return ('TRAV',S[q],''.join(map(str,newK)),st/NW)
    # bounce: depth of edits
    diff=[i for i in range(len(tp)) if tp[i]!=(K*NW)[i]]
    depth=(max(diff)+1 if left else len(tp)-min(diff)) if diff else 0
    return ('BOUNCE',S[q],depth)
kinds=['101111111']; seen=set()
while kinds:
    k=kinds.pop(); 
    if k in seen: continue
    seen.add(k); K=list(map(int,k))
    for left in (True,False):
        for s in range(6):
            r=run(s,K,left)
            print(k,'from-left' if left else 'from-right',S[s],'->',r)
            if r[0]=='TRAV' and r[2] not in seen: kinds.append(r[2])
