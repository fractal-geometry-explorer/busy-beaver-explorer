#!/usr/bin/env python3
"""Learn a class of left-end tapes from runs and test it (needs ../fourones/one_step and ./one_pass in the current directory:
g++ -O2 -o one_step ../fourones/one_step.cpp; g++ -O2 -o one_pass one_pass.cpp).
A tape in words is cut into runs (a^n, b^n, 0, 1); a run becomes its length up to TA (a) or TB (b), beyond that "long" with its
length mod MOD; the first P runs also carry their position and a final 1 is its own token. The class is every tape all of whose
windows of KG runs were seen in the orbits of NS random standard tapes. Each round samples NS members, runs one pass, reports
members that create three 1s or halt, and adds the windows of the images. With SEED the class is kept in a .pkl file and a
later call continues from it. usage: learn_class.py TA TB KG MOD ROUNDS NS [P [SEED]]"""
import collections, os, pickle, random, re, subprocess, sys
W={'a':'10','b':'110','0':'0','1':'1'}
TA,TB,KG,MOD=6,4,3,2
P=8
def conf(ta,tb,kg,mod=2):
    global TA,TB,KG,MOD; TA,TB,KG,MOD=ta,tb,kg,mod
def runs(w): return [(m.group(0)[0],len(m.group(0))) for m in re.finditer(r'a+|b+|0|1',w)]
def ab(s,n):
    if s in '01': return s
    T=TA if s=='a' else TB
    return s+str(n) if n<=T else s+'L'+str(n%MOD)
def absw(w):
    r=runs(w); L=len(r)
    return tuple(['^']*(KG-1)+[(str(i)+':' if i<P else '')+('1e' if s=='1' and i==L-1 else ab(s,n)) for i,(s,n) in enumerate(r)]+['$'])
def grams(w):
    t=absw(w); return [t[i:i+KG] for i in range(len(t)-KG+1)]
def cells(w): return '0'+''.join(W[c] for c in w)
def orbit(ws,steps,K):
    inp='\n'.join(cells(w) for w in ws)+'\n'
    return [l for l in subprocess.run(['./one_step',str(steps),str(K),'1'],input=inp,capture_output=True,text=True).stdout.split('\n') if l not in('END','TIMEOUT','')]
def onepass(ws,steps=20000000):
    inp='\n'.join(cells(w) for w in ws)+'\n'
    return [l.split('\t')[1] for l in subprocess.run(['./one_pass',str(steps),'1'],input=inp,capture_output=True,text=True).stdout.rstrip('\n').split('\n')]
def conc(t,big):
    t=t.split(':')[-1]
    if t[0] in '01': return t[0]
    s=t[0]; T=TA if s=='a' else TB
    if t[1]!='L': return s*int(t[1:])
    r=int(t[2:]); n=T+1+random.choice([0,0,1,2,3,5,8,random.randint(0,big)])*1
    while n%MOD!=r: n+=1
    return s*n
def sample(G,big=40,maxlen=14):
    nxt=collections.defaultdict(list)
    for g in G: nxt[g[:-1]].append(g[-1])
    while True:
        st=tuple(['^']*(KG-1)); out=[]
        while len(out)<maxlen:
            t=random.choice(nxt[st])
            if t=='$': return ''.join(conc(x,big) for x in out)
            out.append(t); st=st[1:]+(t,)
ta,tb,kg,mod,rounds,ns=map(int,sys.argv[1:7]); conf(ta,tb,kg,mod); P=int(sys.argv[7]) if len(sys.argv)>7 else 8; random.seed(1)
def std():
    w='a'*random.choice([0,1,2,4,5,6,7,8,9,10,11,12,13,15,18,21,24,30])
    for _ in range(random.randint(0,3)): w+='0a'+'b'*random.randint(1,9)+'a'*random.choice([0,1,2,3,4,5,6,7,8,9,10,14,20])
    return w+'0a'+'b'*random.randint(0,12)+'1'
seeds=sorted({std() for _ in range(ns)})
G=set()
for w in orbit(seeds,400000,100000):
    if w!='HALT': G.update(grams(w))
    else: print('HALT in seed orbit')
PK='G_%d_%d_%d_%d.pkl'%(ta,tb,kg,mod)
if len(sys.argv)>8 and os.path.exists(PK): G|=pickle.load(open(PK,'rb'))
random.seed(int(sys.argv[8]) if len(sys.argv)>8 else 1)
print('seeds',len(seeds),'grams',len(G),flush=True)
for it in range(rounds):
    ws=sorted({sample(G) for _ in range(ns)}); res=onepass(ws); c=collections.Counter(); new=set(); ex=[]
    for w,r in zip(ws,res):
        k=r.split()
        if k[0]!='NEXT': c[k[0]]+=1; ex.append((w,r[:60])); continue
        g=set(grams(k[1] if len(k)>1 else ''))-G
        if g: c['leaves']+=1; new|=g; (len(ex)<8 and ex.append((w,k[1][:80],sorted(g)[:2])))
        else: c['in']+=1
    print('round',it,len(ws),dict(c),'new grams',len(new),flush=True)
    for e in ([x for x in ex if len(x)==2][:6]+ex[:4]): print('   ',e)
    if c['BIRTH']+c['HALT']+c['OK']+c['EDGE']: break
    if not new: break
    G|=new
    pickle.dump(G,open(PK,'wb'))

