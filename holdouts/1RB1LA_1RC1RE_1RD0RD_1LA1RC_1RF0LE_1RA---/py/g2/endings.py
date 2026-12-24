"""What happens when the stock of the second counter runs out, as a function of the stock length S.
  python3 endings.py S WALL [TOP]
Start: py/g2/start.txt with its last run w^6291382 replaced by w^S and, if TOP is given, the block u^3145728 left of it by u^TOP.  Only live levels are jumped (blocks growing to
the right); all else is simulated exactly.  Prints the long runs of the tape just before the stock is gone and at
twelve checkpoints after the tape left of the stock has changed, and the new stock if there is one."""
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
changed=False; t0=time.time(); before=None; gone=None; calm=0; nws0=None
while not s.halted and time.time()-t0<wall:
    c=run_to_ckpt(s,maxmacro=3*10**7)
    if c is None: print(S,TOP,'NOCKPT halted',s.halted); break
    L=c[0]; rs=runs(L); ws=[n for k,n in rs if k=='w']
    if nws0 is None: nws0=len(ws)
    if gone is None:
        if len(ws)<nws0 or (ws and ws[-1]>S+50):
            gone=rs
            # the part of the tape left of the stock, as it was before
            i=max(j for j,(k,n) in enumerate(before) if k=='w'); pre0=before[:i]
        else: before=rs
    sp=split2(L)
    if sp is None: continue
    p,lv,t=sp; cj=LV.cmax(lv,t)
    if cj<=0: continue
    if gone is not None:
        npre=len(pre0)
        if changed or [k for k,n in rs[:npre]]!=[k for k,n in pre0] or any(abs(a[1]-b[1])>1000 for a,b in zip(rs[:npre],pre0)):
            changed=True; calm+=1
            if calm>=12: after=rs; break
    load(s,parse(LV.apply(p,lv,t,cj)),[('1',1)],0,0)
else: after=None
if s.halted: print(S,TOP,'HALT')
elif gone is None: print(S,TOP,'stock not used up in time')
elif not changed: print(S,TOP,'S mod 11 =',S%11,'| stock gone, no new stock in time; the block on the left went from',pre0[-1][1],'to',runs(c[0])[len(pre0)-1][1],'| live blocks',len([1 for k,n in runs(c[0]) if k=='u'])-len([1 for k,n in pre0 if k=='u']))
else:
    after=after if 'after' in dir() and after else gone
    bw=[n for k,n in before if k=='w']; aw=[n for k,n in after if k=='w']
    bu=[n for k,n in before if k=='u']; au=[n for k,n in after if k=='u']
    kind='new stock w^%d'%aw[-1] if aw and (len(aw)>=len(bw) or aw[-1]!=bw[-2]) else 'no new stock seen'
    print(S,TOP,'S mod 11 =',S%11,'|',kind,'| runs of w before',bw[-3:],'after',aw[-3:],'| block left of the stock when it ended',pre0[-1][1],'| blocks of the live counter then',len(au)-len([1 for k,n in pre0 if k=='u'])+1)
    print('   before:',fmt(before)[-330:]); print('   after: ',fmt(after)[-330:])
