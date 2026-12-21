import pickle,sys
REC=pickle.load(open(sys.argv[1],'rb'))
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
def wv(w):
    v=0
    for d in w: v=4*v+d
    return v
def scan(s,l):
    for d in l:
        if d==2: continue
        if d==3:
            if s: s=False
            else: return None
        else: s=True
    return s
def fits(word,d0,K):
    n=len(word); res=[]
    for Lw in range(n,-1,-1):
        Q=word[:n-Lw]; ws=word[n-Lw:]
        if 3 in Q: continue
        lowc=3 if d0 in (2,3) else d0
        if scan(False,ws+[lowc]) is None: continue
        if 3*(wv(ws+[d0])+K) < 2*(4**(Lw+1)-1): res.append(Lw)
    return res
for (rnd,tp,word,d0,g,nxt,lr) in REC:
    K=(g-1)/2
    w=''.join(N[x] for x in word)
    f=fits(word,d0,int(K)) if K==int(K) else 'oddK'
    ws=w if len(w)<60 else w[:25]+'...'+w[-25:]
    print(rnd,tp,'len',len(word),ws+'|'+N[d0],'g',g,'next',nxt,'K',K,'fit',(f[0] if f else 'NONE') if isinstance(f,list) else f)
