import pickle,sys
exec(open('rsim2.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim2.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
def geo(g):
    for k in range(1,6000):
        if 2*4**k-2==g: return k
        if 2*4**k-2>g: return None
def fmt(W):
    packs=[];cur=[];i=0
    while i<len(W):
        if W[i:i+4]==TAIL: packs.append(cur); cur=[]; i+=4; continue
        g=W[i][1]; k=geo(g)
        cur.append(('q%d'%k) if k else ('L%d'%len(str(g)) if g>10**6 else str(g))); i+=2
    if cur: packs.append(cur+['(noT)'])
    out=[]
    for p in packs:
        # compress q runs
        s=[];j=0
        while j<len(p):
            if p[j].startswith('q'):
                a=int(p[j][1:]); b=a; j+=1
                while j<len(p) and p[j]==('q%d'%(b-1)): b-=1; j+=1
                s.append('q%d..%d'%(a,b))
            else: s.append(p[j]); j+=1
        out.append(' '.join(s))
    return ' | '.join(out)
for k in range(1,int(sys.argv[1])+1):
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    print(k,fmt(W))
