import pickle,sys
from ana import wv,scan,N
REC=pickle.load(open(sys.argv[1],'rb'))
def geok(g):
    for k in range(1,200):
        if 2*4**k-3==g: return k
    return None
i=0
while i<len(REC):
    rnd,tp,word,d0,g,nxt,lr=REC[i]
    k=geok(g)
    if k and nxt==(1,6):
        # maximal run of geometric markers ending in tail record (g=5,next (1,9))
        j=i; kk=k; ok=True
        while REC[j][4]==2*4**kk-3 and REC[j][5]==(1,6): j+=1; kk-=1
        isTail = REC[j][4]==5 and REC[j][5]==(1,9)
        L=len(word); v=wv(word+[d0])
        slack=2*(4**(L+1)-1)-3*v-4*4**k
        inv=scan(False,word+[3 if d0 in (2,3) else d0]) is not None
        print('round',rnd,'k0',k,'n',j-i,'ends k',kk,'tail' if isTail else 'NO TAIL','d0',d0,'Inv',inv,'slack>=0',slack>=0,'slack/4^(L+1)=%.4f'%(slack/4**(L+1)),'3 in word',3 in word)
        i=j+1
    else: i+=1
