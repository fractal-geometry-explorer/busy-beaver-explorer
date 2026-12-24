"""What happens when the stock of the second counter runs out: a test on shortened stocks.

  python3 multi.py WALL_SECONDS

Starts from start.txt and, whenever the last run w^n on the tape has n >= 100, replaces it by w^(11 + n mod 11).
Only the levels of the live counter are jumped (blocks increasing to the right); everything else, in particular
every carry out of the live counter, is simulated exactly.  Prints the long runs of the tape at each change of the
list of w-runs.  The tapes are synthetic: they show the mechanism, not the real run."""
import sys,re,time,pickle
import os; G=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,G)
from trip import *
import levels as LV
wall=float(sys.argv[1])
start=open(G+'/start.txt').read().strip()
def split2(left):
    r=LV.split(left)
    if r is None: return r
    p,lv,t=r; k=len(lv); nxt=t[2]
    while k>0 and lv[k-1][1]<=nxt: nxt=lv[k-1][1]; k-=1
    if k>0:
        pre=LV.join(p,lv[:k],t); p=pre[:pre.rindex(' '+LV.TSETS[t[0]][t[1]]+' u^')]; lv=lv[k:]
    return p,lv,t
def shorten(L):
    ms=list(re.finditer(r'w\^(\d+)',L))
    if not ms: return L,False
    m=ms[-1]; n=int(m.group(1))
    if n<100: return L,False
    return L[:m.start()]+'w^%d'%(11+n%11)+L[m.end():],True
def summ(t):
    return ' '.join(f'{m.group(1)}^{m.group(2)}' if len(m.group(2))<9 else f'{m.group(1)}^~1e{len(m.group(2))-1}' for m in re.finditer(r'(?<![\w^])([uwa1])\^(\d+)',t) if int(m.group(2))>=100)
s=Sim(); L0,_=shorten(start); load(s,parse(L0),[('1',1)],0,0)
t0=time.time(); nj=0; lastw=None; out=open(os.devnull,'w')
while not s.halted and time.time()-t0<wall:
    c=run_to_ckpt(s,maxmacro=3*10**7)
    if c is None: print('NOCKPT/halt',s.halted); break
    L=c[0]; out.write(L+'\n')
    L2,ch=shorten(L)
    if ch:
        print('NEW STOCK shortened; tape big runs:',summ(L)); L=L2; load(s,parse(L),[('1',1)],0,0)
    ws=re.findall(r'w\^(\d+)',L)
    if lastw is not None and len(ws)!=len(lastw): print('w-runs',lastw,'->',ws,'| levels:',summ(L)[-400:])
    lastw=ws
    sp=split2(L)
    if sp is None: print('unparsed ckpt',L[-200:]); continue
    p,lv,t=sp; cj=LV.cmax(lv,t)
    if cj<=0: continue
    newL=LV.apply(p,lv,t,cj); nj+=1; load(s,parse(newL),[('1',1)],0,0)
l,r=dump(s); print('END jumps',nj,'halted',s.halted,'st','ABCDEF'[s.st]); print(summ(show(l)))
