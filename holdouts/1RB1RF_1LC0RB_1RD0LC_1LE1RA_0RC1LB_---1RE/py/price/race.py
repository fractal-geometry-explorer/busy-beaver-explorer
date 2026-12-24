# Event timeline per round: 'O' = overflow V(01|end); port events inside B with (#digits above, #ones above).
import sys, model
from model import *
DIG=('000','010'); ENDS=('01','001','011','0111'); FR=('0','01','0110')
def pureB(t,i): return all(x in DIG or x in FR for x in t[i:-1]) and t[-1] in ENDS
olaw=model.law; ev=[]
def law2(op,toks):
    r=olaw(op,toks)
    if op=='V' and len(toks)==1 and toks[0]=='01': ev.append(('O',))
    elif (op=='P' or (toks[0] in FR and len(toks)>1)) and pureB(toks,0):
        n=r[2]; rest=toks[n:-1]
        ev.append(('p' if op=='P' else 'v', len(rest), sum(x=='010' for x in rest)))
    return r
model.law=law2
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[0][4:]); best=[]
for r in range(int(sys.argv[1])):
    ev.clear()
    Z=model.applyP(Z); Z=tok(''.join(Z).rstrip('0'))
    if r>=100:
        ps=[e for e in ev if e[0]!='O']
        if ps:
            m=min(e[2] for e in ps)
            # overflows before first port event in B
            k=next(i for i,e in enumerate(ev) if e[0]!='O'); ob=sum(1 for e in ev[:k] if e[0]=='O')
            print(r, m, min(e[1] for e in ps), ob, sum(1 for e in ev if e[0]=='O'), ' '.join(e[0] if e[0]=='O' else f'{e[0]}{e[1]}/{e[2]}' for e in ev), flush=True)
