"""Tests macro.py (accelerated) against oracle.c (one published token rule at a time) on 20,000 random states."""
import macro,random,sys,subprocess
W={"A":"102","B":"10","x":"1"}
def enc(s): return "01"*4+"".join(W[t[0]]*int(t[1:]) for t in s.split())
def par(S,mx):
    p=subprocess.run(["./oracle",str(mx)],input="\n".join(map(enc,S))+"\n",capture_output=True,text=True)
    return [x.split(" ",1) for x in p.stdout.splitlines()]
r=random.Random(int(sys.argv[1]));S=[]
for i in range(20000):
    n=r.randint(1,6);f=r.random()
    if f<.5: s=' '.join(f'A{int(3**r.uniform(0,3.8))-r.randint(0,1)} B5 x1' for _ in range(n))
    else: s=' '.join(r.choice([f'A{r.randint(1,30)}',f'B{r.randint(1,40)}','x1','x1',f'A1',f'B1']) for _ in range(2*n))
    S.append(s+' '+r.choice(['B1','B2','B1 x1 B1','B5','B4 x1 B1','A1 B2','B1 A1 B2','B7']))
def canon(w):
    out=[]
    for q in w.split():
        c,n=q[0],int(q[1:])
        if n==0: continue
        if out and out[-1][0]==c: out[-1][1]+=n
        else: out.append([c,n])
    return ' '.join(f'{c}{n}' for c,n in out)
import collections
C=collections.Counter()
for s,(t,o) in zip(S,par(S,3000000)):
    a=macro.show(macro.start(macro.parse(canon(s))).phase(200000))
    o=o.split()[0] if o[0] in 'HST' else o
    if o=='TIMEOUT':C['timeout']+=1;continue
    C[a==o]+=1
    if a!=o and C[False]<9: print(s,'| oracle',o,'| fast',a)
print(C)
