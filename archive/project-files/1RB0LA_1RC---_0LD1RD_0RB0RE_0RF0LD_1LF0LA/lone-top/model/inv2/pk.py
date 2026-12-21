import pickle,sys
exec(open('rsim2.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim2.py').read().split("def predict")[1].split("print('===")[0])
def geo(g):
    b=(g+2).bit_length()-1
    return (b-1)//2 if (b-1)%2==0 and 2*4**((b-1)//2)-2==g else None
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
def packs(W):
    P=[];cur=[];i=0
    while i<len(W):
        if W[i:i+4]==TAIL: P.append(cur); cur=[]; i+=4; continue
        cur.append(W[i][1]); i+=2
    if cur: P.append(cur)
    return P
def desc(p):
    lead=[g for g in p if geo(g) is None]; q=[geo(g) for g in p if geo(g) is not None]
    s=[]
    for g in lead:
        b=g.bit_length(); P2=min((2**(b-1),2**b), key=lambda P: abs(g-P))
        r=g-P2
        s.append('2^%d%+d'%(P2.bit_length()-1,r) if abs(r)<2**(b-12) else 'R%d'%len(str(g)))
    return '[%s] q%s..%s'%(' '.join(s), q[0] if q else '-', q[-1] if q else '-')
for k in range(1,int(sys.argv[2])+1):
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    if k>=int(sys.argv[1]): print('W_%d'%(k+1),' | '.join(desc(p) for p in packs(W)))
