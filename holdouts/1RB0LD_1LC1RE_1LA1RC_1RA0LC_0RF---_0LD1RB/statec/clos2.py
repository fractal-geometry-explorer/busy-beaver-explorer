QI=[[(1,1,0),(4,1,0)],[(2,1,1),(1,1,0)],[(0,1,0),(3,0,1)],[(2,1,0),(1,0,1)],[(5,0,0),None],[(3,0,1),(0,1,0)]]
S='ABCDEF'
def run(s,K,left,NW):
    L=len(K); tp=K*NW; h=0 if left else len(tp)-1; q=s; bstates=[]; st=0
    while 0<=h<len(tp):
        tr=QI[q][tp[h]]
        if tr is None: return ('HALT',)
        q2,w,mr=tr; tp[h]=w; nh=h+(1 if mr else -1)
        # record state when the head first crosses each word boundary in travel direction
        if left and mr and nh%L==0: bstates.append((nh//L,S[q2]))
        if (not left) and (not mr) and h%L==0: bstates.append((h//L,S[q2]))
        h=nh; q=q2; st+=1
    return ('L' if h<0 else 'R',S[q],bstates,tp,st)
import itertools
res={}
for k in ['101111111','010101010','111011111','100101010','111110111','101001010','110111111','001010101','111101111','010010101','011111111','101010100']:
    K=list(map(int,k))
    for left in (True,False):
        for s in range(6):
            a=run(s,K,left,200); 
            if a[0]=='HALT': continue
            trav=(a[0]=='R')==left
            if not trav: continue
            b=run(s,K,left,500)
            # boundary crossing states: set over middle
            mids=set(x[1] for x in a[2][10:-10])
            # crossings per boundary in middle
            from collections import Counter
            cnt=Counter(x[0] for x in a[2]); mc=set(cnt[i] for i in range(20,180))
            print(k,'L' if left else 'R',S[s],'exit',a[1],b[1],'boundary states',mids,'crossings/boundary',mc,'steps/word',a[4]/200,b[4]/500)
