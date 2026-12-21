import sys,random; FV=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/hillS.py').read().split('random.seed(int(SAVE[1]))')[0])
from fractions import Fraction as Fr
def val(ts):
    w=0; v=Fr(0)
    for t in ts:
        if t=='D': w-=1
        else: v+=(1 if t=='b' else 0)*Fr(2)**w; w+=1
    return v
Is=['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb']
def inv(ts):
    if None in ts or ts[-17:] and ''.join(ts[-17:]) not in Is: return False
    return okf(ts[40:-17]) and Sof(ts[:-17])<=9 and ''.join(ts[:40])==''.join(Pt)
random.seed(int(FV[1])); rows=[]
gens=[]
for _ in range(int(FV[2])):
    mode=random.random()
    if mode<0.4:
        k=random.randint(8,30); r=k+8 if True else 0
        F=['D']*(k)+[random.choice('ab') for _ in range(k+8)]
    else:
        F=[]; w=-8; L=random.randint(15,120); pD=random.choice([0.45,0.5,0.55])
        while len(F)<L or w!=0:
            t='D' if (w>=1 or random.random()<pD) else random.choice('ab')
            F.append(t); w+= -1 if t=='D' else 1
            if len(F)>4*L: break
        if w!=0: continue
    if not okf(F) or Sof(Pt+F)>9: continue
    I=random.choice(Is)
    B=Pt+F+list(I); v=val(B); fr=float(v-int(v))
    try: out=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I))); ok=inv(out)
    except Halt: ok='HALT'
    rows.append((fr,ok,int(v)))
rows.sort()
for r in rows: print('%.6f %s %d'%r)
