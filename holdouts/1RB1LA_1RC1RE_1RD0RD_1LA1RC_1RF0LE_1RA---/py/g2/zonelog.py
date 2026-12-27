"""Log of the tape between the block left of the stock and the live counter, one line per change.
  python3 zonelog.py S WALL TOP WIDTH LINES
Start: start.txt with its last run w^6291382 replaced by w^S and the block u^3145728 left of it by u^TOP.  Only live
levels are jumped; all else is simulated exactly.  Each line: checkpoint number | WIDTH characters of the tape from
the marker of that block on.  Used for the README section "The bottom of the second counter"."""
import sys,re,time,os
G=os.path.dirname(os.path.abspath(__file__))
from trip import *
import levels as LV
S=int(sys.argv[1]); wall=float(sys.argv[2]); TOP=int(sys.argv[3]) if len(sys.argv)>3 else 3145728
start=open(G+'/start.txt').read().strip().replace('w^6291382','w^%d'%S).replace('u^3145728','u^%d'%TOP)
def split2(left):
    r=LV.split(left)
    if r is None: return r
    p,lv,t=r; k=len(lv); nxt=t[2]
    while k>0 and lv[k-1][1]<=nxt: nxt=lv[k-1][1]; k-=1
    if k>0:
        pre=LV.join(p,lv[:k],t); p=pre[:pre.rindex(' '+LV.TSETS[t[0]][t[1]]+' u^')]; lv=lv[k:]
    return p,lv,t
def runs(t): return [(m.group(1),int(m.group(2))) for m in re.finditer(r'(?<![\w^])([uwa10])\^(\d+)',t) if int(m.group(2))>={'u':40,'w':3,'a':12,'1':30,'0':30}[m.group(1)]]
def fmt(rs): return ' '.join(f'{k}^{n}' if n<10**7 else f'{k}^~1e{len(str(n))-1}' for k,n in rs)

s=Sim(); load(s,parse(start),[('1',1)],0,0)
prev=None; n=0; hist=[]
key='u^%d'%TOP
while not s.halted:
    c=run_to_ckpt(s,maxmacro=3*10**7)
    if c is None: print('NOCKPT'); break
    L=c[0]; n+=1
    i=L.find('u^786421'); 
    i=L.find('w^1572810'); m0=re.search(r'u\^7864\d\d (.*?u a 1\^6 a 1\^8 u\^2 )',L[i:])
    j=i+m0.end(); seg=L[j:j+int(sys.argv[4])]
    key=seg[:seg.find(' u a^7 u^')] if ' u a^7 u^' in seg else seg
    if key!=prev:
        prev=key; hist.append(seg); print(n,'|',seg,flush=True)
        if len(hist)>int(sys.argv[5]): break
    sp=split2(L)
    if sp is None: continue
    p,lv,t=sp; cj=LV.cmax(lv,t)
    if cj<=0: continue
    load(s,parse(LV.apply(p,lv,t,cj)),[('1',1)],0,0)
