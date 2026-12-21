exec(open('/tmp/w/mid.py').read().split('random.seed(7); st={}')[0])
import random, sys
import os; C=float(os.environ.get('CB','300')); HM=int(os.environ.get('HM','2')); PDT=float(os.environ.get('PDT','0.1'))
def invc(ts):
    if None in ts or ''.join(ts[:40])!=''.join(Pt): return False
    return exc(ts)==17 and Sof(ts[:-17])<=C
random.seed(11); st={}; S_out=[]; fmax=0; ex=None
for _ in range(600):
    top=[random.choice('ab') if random.random()<1-PDT else 'D' for _ in range(17)]
    need=17-exc(top)
    h=[]; w=-8; L=random.randint(10,150); pD=random.choice([0.3,0.4,0.45,0.5,0.55])
    while len(h)<L or w!=need:
        if w>HM: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need: continue
    B=Pt+h+top
    if not invc(B): continue
    Y=''.join(h+top); f=flush(Y,300000); fmax=max(fmax,f or 10**9)
    try: t1=toks(epoch(P+''.join(T[c] for c in Y))); r='in' if invc(t1) else 'OUT'
    except Halt: r='HALT'
    st[r]=st.get(r,0)+1
    if r=='in': S_out.append(Sof(t1[:-17]))
    if r!='in' and ex is None: ex=(''.join(h),''.join(top),''.join(x or '?' for x in t1[40:]) if r=='OUT' else '')
print('C',C,st,'max flush',fmax,'S_out max %.1f'%max(S_out+[0]),'example',ex)
