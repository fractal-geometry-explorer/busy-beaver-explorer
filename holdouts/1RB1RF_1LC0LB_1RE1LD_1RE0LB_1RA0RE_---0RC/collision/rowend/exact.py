W=[[1,1],[1,0],[1,1],[1,0],[1,0],[0,0]]
M=[[1,1],[-1,-1],[1,-1],[1,-1],[1,1],[0,1]]
NX=[[1,5],[2,1],[4,3],[4,1],[0,4],[-1,2]]
PAD=12
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
def sendx(st,X):
    pre=[0,1,1,0]*PAD if st==4 else [1,1,0,1]*PAD
    t=pre+list(X); h=0 if st==4 else len(pre); steps=0
    while h>=0:
        if h>=len(t): t+=[0]*(h-len(t)+1)
        b=t[h]; nx=NX[st][b]
        if nx<0: return ('HALT',h)
        t[h]=W[st][b]; h+=M[st][b]; st=nx; steps+=1
        if steps>10**7: return ('long',)
    if st not in (1,3): return ('ret'+'ABCDEF'[st],)
    k=0
    while k+4<=len(t) and t[k:k+4]==[0,1,1,0]: k+=4
    pass
    rest=t[k:]
    while rest and rest[-1]==0: rest.pop()
    return ('ok',rest)
def show(X):
    s=''.join(map(str,X)); s+= '0'*((-len(s))%4)
    ws=[s[i:i+4] for i in range(0,len(s),4)]
    out=[DEC.get(w,'['+w+']') for w in ws]
    r=[];i=0
    while i<len(out):
        if out[i]=='1':
            j=i
            while j<len(out) and out[j]=='1': j+=1
            r.append('1^%d'%(j-i) if j-i>1 else '1'); i=j
        else: r.append(out[i]); i+=1
    return ' '.join(r)
def enc(s): 
    E={v:k for k,v in DEC.items()}; out=''
    for tok in s.split():
        if tok.startswith('1^'): out+='1001'*int(tok[2:])
        elif tok in E: out+=E[tok]
        else: out+=tok.strip('[]')
    return [int(c) for c in out]
