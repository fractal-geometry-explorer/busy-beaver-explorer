import pickle,sys
def wv(w):
    v=0
    for d in w: v=4*v+d
    return v
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
REC=pickle.load(open(sys.argv[1],'rb'))
for i in range(len(REC)-1):
    rnd,tp,w,d0,g,nxt,lr=REC[i]; r2=REC[i+1]
    if r2[6]!=lr: continue   # next record must be same gap (mid-gap continuation)
    w2,d2,g2=r2[2],r2[3],r2[4]
    L=len(w); v=wv(w+[d0]); C=2*(4**(L+1)-1)//3
    used=g-g2
    print(rnd,''.join(N[x] for x in w)+'|'+N[d0],'g',g,'->',''.join(N[x] for x in w2)+'|'+N[d2],'g',g2,'used',used,'C-v',C-v,'v2',wv(w2+[d2]),'v',v)
