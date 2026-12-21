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
RC=int(os.environ.get('RC','3'))
import itertools
CONC=[''.join(p) for p in itertools.product(TOKS,repeat=RC)]
def cat(a,b):
    if a is None or b is None: return None
    r=a+b
    return r if len(r)<=4*RC else None
def strip0(r):
    if r is None: return r
    while r.endswith('0000'): r=r[:-4]
    return r
def merge_end(regs):
    regs=regs[:-1]+(strip0(regs[-1]),)
    while len(regs)>=3 and regs[-1] is not None:
        j=regs[-2]; f=regs[-3]
        s=j+regs[-1]
        pad=s+'0'*((-len(s))%4)
        if all(pad[i:i+4] in TOKS for i in range(0,len(pad),4)):
            regs=regs[:-3]+(strip0(cat(f,pad)) if f is not None else None,)
        else: break
    return regs
def norm(s,regs):
    k=max((i for i,ch in enumerate(s) if ch in 'OI'),default=-1)
    U,L=s[:k+1],s[k+1:]
    nf=''
    while len(L)>=4 and L[-4:] in TOKS:
        nf=L[-4:]+nf; L=L[:-4]
    if nf: regs=merge_end((cat(nf,regs[0]),)+regs[1:])
    if not L: return (U,regs)
    if U and len(L)<=LKEEP: return (U+L,regs)
    i=0
    while i+4<=len(L) and L[i:i+4] in TOKS: i+=4
    tail=L[i:]
    if len(tail)<=JMAX:
        if (len(regs)-1)//2>=KMAX: over.add((s,regs)); return None
        return (U,merge_end((L[:i] if i<=4*RC else None,tail)+regs))
    return (U+L,regs)
def pops(st):
    c,regs=st
    if c: return [(c[0],(c[1:],regs))]
    f=regs[0]; res=[]
    if f is None:
        for t in TOKS:
            for g in [None]+CONC: res.append((t[0],(t[1:],(g,)+regs[1:])))
        return res
    if f: return [(f[0],(f[1:4],(f[4:],)+regs[1:]))]
    if len(regs)==1: return [('0',('000',('',)))]
    j=regs[1]; return [(j[0],(j[1:],regs[2:]))]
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
Sum=defaultdict(set); Reach=set(); work=[]; inwork=set(); callers=defaultdict(set); bad={}; PROV={}; CUR=[None]
def call(q,cl):
    callers[q].add(cl)
    if q not in PROV: PROV[q]=(cl,CUR[0])
    if q not in Reach: Reach.add(q); work.append(q); inwork.add(q)
    return Sum[q]
def chain(q):
    k=0
    while q in PROV and k<8:
        cl,info=PROV[q]; print('   ',q[0][-60:],q[1],'<- rule',info,flush=True)
        if not isinstance(cl,tuple) or (cl and cl[0]=='TOP'): break
        q=cl; k+=1
EXP={}
def rule(q):
    out=set()
    if q not in EXP: EXP[q]=list(expand(q))
    for r,p,win in EXP[q]:
        CUR[0]=(r[0] if r else None,win)
        if r is None:
            if q not in bad:
                bad[q]=p; print('BADNOW',q,p,flush=True); chain(q)
            continue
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
import longrun, time
def canon_start():
    P=os.environ.get('XPRE','')
    return norm(UP+P,(None,))
top=set(); topwork=[]
def addtop(j,s):
    if s is None: return
    if (j,s) not in top: top.add((j,s)); topwork.append((j,s)); call(s,('TOP',j))
MODE=os.environ.get('MODE','front')
st=longrun.load(default=None)
if st is None:
    n=0; epochs=defaultdict(set)
    if MODE=='front': addtop(0,canon_start())
    else: call(eval(MODE),'X')
else:
    Sum=defaultdict(set,st['Sum']); Reach=st['Reach']; callers=defaultdict(set,st['callers']); work=st['work']; inwork=set(st['work'])
    top=st['top']; topwork=st['topwork']; n=st['n']; epochs=defaultdict(set,st['epochs']); bad=st['bad']; PROV=st['PROV']; over=st['over']
    print('resumed at',n,len(Reach),flush=True)
lastck=time.time()
def ckpt():
    longrun.save({'Sum':dict(Sum),'Reach':Reach,'callers':dict(callers),'work':work,'top':top,'topwork':topwork,'n':n,'epochs':dict(epochs),'bad':bad,'PROV':PROV,'over':over}, progress='n=%d reach=%d bad=%d work=%d'%(n,len(Reach),len(bad),len(work)))
while (work or topwork) and n<MAXN:
    while work and n<MAXN:
        q=work.pop(); inwork.discard(q); o=rule(q); n+=1
        if n%5000==0:
            print('..',n,len(Reach),len(bad),len(over),len(work),flush=True)
            if time.time()-lastck>480: ckpt(); lastck=time.time()
        if not o<=Sum[q]:
            Sum[q]|=o
            for cl in callers[q]:
                if isinstance(cl,tuple) and cl[0]=='TOP': topwork.append((cl[1],q))
                elif cl!='X' and cl not in inwork: work.append(cl); inwork.add(cl)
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
ckpt()
print('done',n,'reach',len(Reach),'bad',len(bad),'over',len(over))
for k in epochs: print('EPOCH',k)
for q in list(bad)[:6]: print('BAD',q,bad[q]); chain(q)
for o in list(over)[:5]: print('OVER',o)
if os.environ.get('SHOW'):
    for q in sorted(Reach,key=str): print(q, sorted(Sum[q],key=str))

import pickle
open(os.path.join(os.environ.get('LR_CKPT','.'),'RESULT.txt'),'w').write('done n=%d reach=%d bad=%d over=%d epochs=%r\n'%(n,len(Reach),len(bad),len(over),dict(list(epochs.items())[:50])))
if os.environ.get('DUMP'):
    pickle.dump({'Sum':dict(Sum),'Reach':Reach,'top':top,'epochs':dict(epochs),'bad':bad,'n':n,'work':len(work)},open(os.environ['DUMP'],'wb'))
    print('dumped')
