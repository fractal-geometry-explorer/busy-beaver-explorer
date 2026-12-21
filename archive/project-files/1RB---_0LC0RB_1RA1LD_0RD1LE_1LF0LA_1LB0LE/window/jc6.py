import sys,os
from collections import defaultdict
sys.setrecursionlimit(100000)
TOKS=['0110','0010','1100','0000']
JMAX=int(os.environ.get('JMAX','7')); KMAX=int(os.environ.get('KMAX','3')); MAXN=int(os.environ.get('MAXN','10000000')); LKEEP=int(os.environ.get('LKEEP','8'))
RULES=[('01','00',0),('000','011',0),('0010','0110',1),('00110','01100',1),('0011100','0110110',1),('1100','1100',2),('1101100','1100',7)]
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
UP=F0.replace('0','O').replace('1','I')
def plain(s): return s.replace('O','0').replace('I','1')
over=set()
# state: (c, regs) regs=(f1,j1,f2,j2,...,fk,jk,flast); f in E,P,A ; final region: tokens then 0^inf; E final = all zero
def merge_end(regs):
    # junction followed by all-zero final region -> tokens
    while len(regs)>=3 and regs[-1]=='E':
        j=regs[-2]; f=regs[-3]
        pad=j+'0'*((-len(j))%4)
        if all(pad[i:i+4] in TOKS for i in range(0,len(pad),4)):
            nf='E' if (f=='E' and set(pad)<={'0'}) else ('P' if f!='E' or not set(pad)<={'0'} else 'E')
            if f=='A': nf='A' if set(pad)<={'0'} else 'P'
            regs=regs[:-3]+(nf,)
        else: break
    return regs
def norm(s,regs):
    k=max((i for i,ch in enumerate(s) if ch in 'OI'),default=-1)
    U,L=s[:k+1],s[k+1:]
    folded=False
    while len(L)>=4 and L[-4:] in TOKS:
        if not(len(regs)==1 and regs[0]=='E' and L[-4:]=='0000'): folded=True
        L=L[:-4]
    if folded: regs=('P',)+regs[1:]
    if not L: return (U,regs)
    if U and len(L)<=LKEEP: return (U+L,regs)
    i=0
    while i+4<=len(L) and L[i:i+4] in TOKS: i+=4
    tail=L[i:]
    if len(tail)<=JMAX:
        if (len(regs)-1)//2>=KMAX: over.add((s,regs)); return None
        return (U,merge_end(('P' if i>0 else 'E',tail)+regs))
    return (U+L,regs)
def pops(st):
    c,regs=st
    if c: return [(c[0],(c[1:],regs))]
    f=regs[0]; res=[]
    if len(regs)==1:
        if f in 'PA': res+=[(t[0],(t[1:],('A',))) for t in TOKS]
        if f in 'EA': res.append(('0',('000',('E',))))
        return res
    if f in 'PA': res+=[(t[0],(t[1:],('A',)+regs[1:])) for t in TOKS]
    if f in 'EA': j=regs[1]; res.append((j[0],(j[1:],regs[2:])))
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
Sum=defaultdict(set); Reach=set(); work=[]; callers=defaultdict(set); bad={}; PROV={}; CUR=[None]
def call(q,cl):
    callers[q].add(cl)
    if q not in PROV: PROV[q]=(cl,CUR[0])
    if q not in Reach: Reach.add(q); work.append(q)
    return Sum[q]
def rule(q):
    out=set()
    for r,p,win in expand(q):
        CUR[0]=(r[0] if r else None,win)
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
MODE=os.environ.get('MODE','front')
if MODE=='front': addtop(0,(UP,('P',)))
else: call(eval(MODE),'X')
n=0; epochs=defaultdict(set)
while (work or topwork) and n<MAXN:
    while work and n<MAXN:
        q=work.pop(); o=rule(q); n+=1
        if n%5000==0: print('..',n,len(Reach),len(bad),len(over),flush=True)
        if not o<=Sum[q]:
            Sum[q]|=o
            for cl in callers[q]:
                if isinstance(cl,tuple) and cl[0]=='TOP': topwork.append((cl[1],q))
                elif cl!='X' and cl not in work: work.append(cl)
    while topwork:
        j,q=topwork.pop()
        for s in list(Sum[q]):
            s2=push(s,'O')
            if s2 is None: continue
            if j<3: addtop(j+1,s2)
            else:
                c,regs=s2
                epochs[(plain(c)[-12:],len(c),regs)].add(1)
                pre='00110'+F0
                pc=plain(c)
                if pc.startswith(pre):
                    rest=c[len(pre):]
                    r=norm(plain(rest),regs)
                    if r is not None and r[0]=='': addtop(0,(UP,r[1]))
                    else: print('EPOCH REST',r)
print('done',n,'reach',len(Reach),'bad',len(bad),'over',len(over))
for k in epochs: print('EPOCH',k)
def chain(q):
    k=0
    while q in PROV and k<8:
        cl,info=PROV[q]; print('   ',q[0][-40:],q[1],'<- rule',info)
        if not isinstance(cl,tuple) or (cl and cl[0]=='TOP'): break
        q=cl; k+=1
for q in list(bad)[:6]: print('BAD',q,bad[q]); chain(q)
for o in list(over)[:5]: print('OVER',o)
if os.environ.get('SHOW'):
    for q in sorted(Reach,key=str): print(q, sorted(Sum[q],key=str))
