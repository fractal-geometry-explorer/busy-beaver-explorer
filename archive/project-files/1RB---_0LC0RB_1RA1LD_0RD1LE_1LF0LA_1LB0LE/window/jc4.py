import sys,os
from collections import defaultdict
sys.setrecursionlimit(100000)
TOKS=['0110','0010','1100','0000']
JMAX=int(os.environ.get('JMAX','7')); KMAX=int(os.environ.get('KMAX','3')); MAXN=int(os.environ.get('MAXN','10000000')); LKEEP=int(os.environ.get('LKEEP','16'))
RULES=[('01','00',0),('000','011',0),('0010','0110',1),('00110','01100',1),('0011100','0110110',1),('1100','1100',2),('1101100','1100',7)]
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
UP=F0.replace('0','O').replace('1','I')
def plain(s): return s.replace('O','0').replace('I','1')
over=set()
def norm(s,js):
    k=max((i for i,ch in enumerate(s) if ch in 'OI'),default=-1)
    U,L=s[:k+1],s[k+1:]
    while len(L)>=4 and L[-4:] in TOKS: L=L[:-4]
    if not L: return (U,js)
    if U and len(L)<=LKEEP: return (U+L,js)
    i=0
    while i+4<=len(L) and L[i:i+4] in TOKS: i+=4
    tail=L[i:]
    if len(tail)<=JMAX:
        if len(js)>=KMAX: over.add((s,js)); return None
        return (U,(tail,)+js)
    return (U+L,js)
def pops(st):
    c,js=st
    if c: return [(c[0],(c[1:],js))]
    res=[(t[0],(t[1:],js)) for t in TOKS]
    if js: j=js[0]; res.append((j[0],(j[1:],js[1:])))
    return res
PRE=set(r[0][:i] for r in RULES for i in range(len(r[0])))
def expand(st,pref=''):
    p=plain(pref)
    for r in RULES:
        if r[0]==p: yield r,st,pref; return
    if p not in PRE: yield None,pref,None; return
    for ch,rest in pops(st): yield from expand(rest,pref+ch)
def case(rep,win): return ''.join((r.replace('0','O').replace('1','I') if w in 'OI' else r) for r,w in zip(rep,win))
def push(st,w):
    if st is None: return None
    return norm(w+st[0],st[1])
Sum=defaultdict(set); Reach=set(); work=[]; callers=defaultdict(set); bad={}
def call(q,cl):
    callers[q].add(cl)
    if q not in Reach: Reach.add(q); work.append(q)
    return Sum[q]
def rule(q):
    out=set()
    for r,p,win in expand(q):
        if r is None: bad[q]=p; continue
        pre,rep,kind=r
        rp=case(rep,win)
        if kind==0: out.add(push(p,rp)); continue
        for pp in list(call(p,q)):
            if kind==1: out.add(push(pp,rp))
            elif kind==2:
                for p3 in list(call(pp,q)): out.add(push(p3,rp))
            else:
                a=push(pp,case('110',win[4:7]))
                if a is None: continue
                for p3 in list(call(a,q)): out.add(push(p3,case('1100',win[:4])))
    out.discard(None)
    return out
top=set(); topwork=[]
def addtop(j,s):
    if s is None: return
    if (j,s) not in top: top.add((j,s)); topwork.append((j,s)); call(s,('TOP',j))
addtop(0,(UP,()))
n=0; epochs=defaultdict(set)
while (work or topwork) and n<MAXN:
    while work and n<MAXN:
        q=work.pop(); o=rule(q); n+=1
        if n%2000==0: print('..',n,len(Reach),len(bad),len(over),flush=True)
        if not o<=Sum[q]:
            Sum[q]|=o
            for cl in callers[q]:
                if isinstance(cl,tuple) and cl[0]=='TOP': topwork.append((cl[1],q))
                elif cl not in work: work.append(cl)
    while topwork:
        j,q=topwork.pop()
        for s in list(Sum[q]):
            s2=push(s,'O')
            if s2 is None: continue
            if j<3: addtop(j+1,s2)
            else:
                c,js=s2
                epochs[(plain(c),js)].add(c)
                pre='00110'+F0
                pc=plain(c)
                if pc.startswith(pre):
                    rest=c[len(pre):]
                    # restart: new front = UP, rest is X-part (lowercase/uppercase) 
                    r=norm(rest.lower().replace('o','0').replace('i','1'),js)
                    if r is not None and r[0]=='': addtop(0,(UP,r[1]))
                    else: print('EPOCH REST',r)
                else: print('FRONT MISMATCH',pc[:120],js)
print('done',n,'reach',len(Reach),'bad',len(bad),'over',len(over))
for k in epochs: print('EPOCH',k[0][-30:],k[1],len(k[0]))
for q,p in list(bad.items())[:12]: print('BAD',q,p)
for o in list(over)[:5]: print('OVER',o)
