"""Follow a run past the reach of msimh with the jump simulator:  python3 gen2.py N WALL_SECONDS [--check]
reads the END line of oN.txt.  Levels are parsed by glv.py; only blocks that grow to the right are jumped, every
carry out of them and every collapse is simulated exactly (py/g2/bsim.py).  Levels are jumped only if a carry passes
and rebuilds every string between them (passes.py).  --check does no jumps and compares the
counter rule with each exact trip."""
import sys,re,time
import os; HERE=os.path.dirname(os.path.abspath(__file__)); G=os.path.join(HERE,'..','g2')
sys.path.insert(0,G); sys.path.insert(1,HERE)
from trip import *
import levels as LV, summ
n=sys.argv[1]; wall=float(sys.argv[2])
line=[l for l in open(f'o{n}.txt') if l.startswith('END')][-1]
st,(steps,hd,l,r)=summ.big(line)
s=Sim(); load(s,parse(l),parse(r) if r.strip() else [],'ABCDEF'.index(hd[0]),1 if hd[1]=='>' else 0)
import glv,passes
def summ_(t):
    return ' '.join(f'{m.group(1)}^{m.group(2)}' if len(m.group(2))<8 else f'{m.group(1)}^~1e{len(m.group(2))-1}' for m in re.finditer(r'(?<![\w^])([uwa10])\^(\d+)',t) if int(m.group(2))>={'u':12,'w':3,'a':8,'1':20,'0':20}[m.group(1)])
def sig(t): return re.sub(r'u\^\S+ ?','',summ_(t))+' L%d'%len(re.findall(r'u\^',summ_(t)))
pend=None; chk=0; bad=0; t0=time.time(); nj=0; last=None; trips=0; unp=0; cut=0
while not s.halted and time.time()-t0<wall:
    c=run_to_ckpt(s,maxmacro=2*10**7)
    if c is None:
        l_,r_=dump(s); print('NOCKPT halted',s.halted,'st','ABCDEF'[s.st],'| L:',summ_(show(l_))[-300:],'| R:',summ_(show(r_))[:200]); 
        if s.halted: break
        continue
    L=c[0]; trips+=1
    sg=sig(L)
    if sg!=last: print(f'j{nj} trips~1e{len(str(trips))-1}',summ_(L)[:330]); last=sg
    p,lv=glv.split(L)
    p,lv,k=passes.trim(p,lv); cut+=k>0
    if len(lv)<2: unp+=1; continue
    if '--check' in sys.argv:
        if pend is not None and pend!=L: print('MISMATCH'); bad+=1
        pend=glv.apply(p,lv,1) if glv.cmax(lv)>=1 else None; chk+=1
        continue
    cj=glv.cmax(lv)
    if cj<=0: continue
    newL=glv.apply(p,lv,cj); nj+=1; trips+=cj; load(s,parse(newL),[('1',1)],0,0)
if '--check' in sys.argv: print('checked',chk,'mismatches',bad)
l_,r_=dump(s); print('END jumps',nj,'unparsed',unp,'cut',cut,'halted',s.halted,'trips~1e%d'%(len(str(trips))-1)); print(summ_(show(l_))[:600])
