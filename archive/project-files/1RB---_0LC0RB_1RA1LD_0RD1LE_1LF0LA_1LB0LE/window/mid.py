exec(open('/tmp/w/two.py').read().split('st={}; worst=None')[0])
import random
TAILS=['aDDabbaabbbbbbbabbb','aDDababbabbbbbbbbabbb','bDDabbaabbbbbabbb','bDDabbbababbbbbbbbbabbb','bDDabbaababbb']
def exc(ts):
    w=0
    for t in ts: w+= -1 if t=='D' else 1
    return w
random.seed(7); st={}
for _ in range(400):
    tail=random.choice(TAILS); need=17-exc(tail)   # excess the head must end at (incl Pre, -8 after Pre)
    h=[]; w=-8; L=random.randint(10,120); pD=random.choice([0.35,0.45,0.5])
    while len(h)<L or w!=need:
        if w>need+6: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need: continue
    if Sof(Pt+h)>300: st['S>300']=st.get('S>300',0)+1; continue
    X=P+''.join(T[c] for c in ''.join(h)+tail)
    try:
        X1=epoch(X); r='inv' if inv(toks(X1)) else ('inv@2' if inv(toks(epoch(X1))) else 'NO')
    except Halt: r='HALT'
    st[r]=st.get(r,0)+1
print(st)
def invmid(ts):
    if None in ts or ''.join(ts[:40])!=''.join(Pt): return False
    s=''.join(ts)
    tl=[t for t in TAILS if s.endswith(t)]
    if not tl: return False
    return exc(ts)==17 and Sof(ts[:len(ts)-len(tl[0])])<=300
def union(ts): return inv(ts) or invmid(ts)
random.seed(8); st={}
for _ in range(500):
    tail=random.choice(TAILS); need=17-exc(tail)
    h=[]; w=-8; L=random.randint(10,150); pD=random.choice([0.3,0.4,0.45,0.5])
    while len(h)<L or w!=need:
        if w>need+8: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need or Sof(Pt+h)>300: continue
    X=P+''.join(T[c] for c in ''.join(h)+tail)
    try: t1=toks(epoch(X)); r='inv' if inv(t1) else ('mid' if invmid(t1) else 'OUT')
    except Halt: r='HALT'
    st[r]=st.get(r,0)+1
print('InvMid inputs ->',st)
random.seed(8)
for _ in range(500):
    tail=random.choice(TAILS); need=17-exc(tail)
    h=[]; w=-8; L=random.randint(10,150); pD=random.choice([0.3,0.4,0.45,0.5])
    while len(h)<L or w!=need:
        if w>need+8: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need or Sof(Pt+h)>300: continue
    X=P+''.join(T[c] for c in ''.join(h)+tail)
    t1=toks(epoch(X))
    if not union(t1):
        print('IN ',''.join(h),'|',tail,'S %.1f'%Sof(Pt+h))
        print('OUT',''.join(x or '?' for x in t1[40:]), 'S %.1f'%Sof(t1[:-17]), 'exc',exc(t1))
        t2=toks(epoch(''.join(T[c] for c in ''.join(t1)))); print('next', 'inv' if inv(t2) else ('mid' if invmid(t2) else 'OUT'))
        break
