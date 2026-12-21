import random,re
T="1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
tr={}
for i,g in enumerate(T.split('_')):
    for r in range(2):
        s=g[3*r:3*r+3]
        if s[0]!='-': tr[(i,r)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
def TR(u):
    out=[];i=0
    runs=re.findall(r'1+0',u)
    assert ''.join(runs)==u
    return ''.join('0'*(len(r)-2)+'11' for r in runs)
def TL(p,state=2):
    t=list(map(int,p)); i=len(t)-1; st=state
    while i>=0:
        w,d,ns=tr[(st,t[i])]; t[i]=w
        if d==1: return None
        i-=1; st=ns
    return ''.join(map(str,t)),"ABCDEF"[st]
def words(u): return ''.join({'111':'x','110':'y'}.get(u[i:i+3],'?') for i in range(0,len(u),3))
random.seed(5)
for _ in range(6):
    w=''.join(random.choice('xy') for _ in range(30))+'y'
    u=''.join({'x':'111','y':'110'}[c] for c in w)
    p=TR(u)
    r=TL(p,2)
    if r is None: print(w,"turn"); continue
    o,st=r
    print(w, words(o), st, words(o[1:]+'0'), words(o[2:]+'00'))
print("---- rule search")
data=[]
for _ in range(3000):
    w=''.join(random.choice('xy') for _ in range(40))+'y'
    u=''.join({'x':'111','y':'110'}[c] for c in w)
    r=TL(TR(u),2)
    if r is None: continue
    o=words(r[0]); data.append((w,o))
for a in range(0,4):
  for b in range(0,4):
    tab={}; ok=True
    for w,o in data:
        for i in range(a,len(w)-b-2):
            key=w[i-a:i+b+1]
            if tab.setdefault(key,o[i])!=o[i]: ok=False;break
        if not ok: break
    print(a,b,ok, len(tab) if ok else '')
tab={}
for w,o in data:
    for i in range(len(w)-3): tab[w[i:i+2]]=o[i]
print(tab)
