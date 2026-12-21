exec(open('/tmp/w/invc.py').read().split('random.seed(11)')[0])
exec(open('/tmp/w/fracv.py').read().split('Is=')[0].split("exec(open('/tmp/w/hillS.py')")[0].replace("import sys,random; FV=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')",""))
from fractions import Fraction as Fr
def val(ts):
    w=0; v=Fr(0)
    for t in ts:
        if t=='D': w-=1
        else: v+=(1 if t=='b' else 0)*Fr(2)**w; w+=1
    return v
import random
random.seed(5); rows=[]
for _ in range(300):
    top=[random.choice('ab') for _ in range(17)] if random.random()<0.5 else list(random.choice(['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb']))
    need=17-exc(top)
    h=[]; w=-8; L=random.randint(10,120); pD=random.choice([0.35,0.45,0.5])
    while len(h)<L or w!=need:
        if w>3: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need: continue
    B=Pt+h+top
    try: t1=toks(epoch(P+''.join(T[c] for c in ''.join(h+top))))
    except Halt: continue
    if None in t1: continue
    rows.append((float(val(B)),float(val(t1)),Sof(B[:-17]),Sof(t1[:-17])))
rows.sort()
for r in rows[::15]: print('Val_in %.4f  Val_out %.4f   S_in %.1f S_out %.1f'%r)
