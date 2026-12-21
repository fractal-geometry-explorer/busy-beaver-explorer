import sys,re
M=sys.argv[1]; cfg=sys.argv[2]; maxn=int(sys.argv[3]) if len(sys.argv)>3 else 10**8
tr={}
for q,s in enumerate(M.split('_')):
    for b in range(2):
        t=s[3*b:3*b+3]
        tr[(q,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
cells=[]
for tok in cfg.split():
    if tok.startswith('c^'): cells+= [1,0,0,0]*int(tok[2:])
    else: cells+=[int(ch) for ch in tok]
T=dict(enumerate(cells)); h=0; st=3; n=0
def desc():
    lo=min(k for k,v in T.items() if v) ; hi=max(k for k,v in T.items() if v)
    s=''.join(str(T.get(i,0)) for i in range(lo,hi+1))
    out=[];i=0;run=0;w=''
    while i<len(s):
        if s.startswith('1000',i): 
            if w: out.append(w); w=''
            run+=1;i+=4;continue
        if run: out.append('c^%d'%run); run=0
        w+=s[i]; i+=1
    if run: out.append('c^%d'%run)
    if w: out.append(w)
    return ' '.join(out)
hist=[]
lo=0
while n<maxn:
    b=T.get(h,0); t=tr[(st,b)]
    if t is None:
        print('HALT at',n,'state',chr(65+st),'head',h); 
        s=''.join(str(T.get(i,0)) for i in range(h-30,h+30)); print(s[:30]+'['+s[30]+']'+s[31:])
        break
    T[h]=t[0]; h+=t[1]; st=t[2]; n+=1
    lo=min(lo,h)
    if st==3 and h==lo and T.get(h,0)==1:
        hist.append((n,desc()))
for x in hist[-int(sys.argv[4]) if len(sys.argv)>4 else -12:]: print(*x)
