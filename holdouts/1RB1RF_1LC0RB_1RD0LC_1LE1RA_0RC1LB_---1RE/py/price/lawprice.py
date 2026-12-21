# price change of each law in laws.txt, with fragment prices [0]=digit 0, [01]Y=4y+11, [0110]=D; a=price of rest X, w=1
from fractions import Fraction as F
import re
def aff(tok):  # returns (A,B): price(tok Y) = A*y + B
    return {'D':(F(1,2),0),'o':(1,0),'0':(2,4),'1':(2,11),'[0]':(2,4),'[01]':(4,11),'[0110]':(F(1,2),0)}[tok]
def comp(toks):
    A,B=F(1),F(0)
    for t in toks:
        a,b=aff(t); B=B+A*b; A=A*a
    return A,B
def parse(side):
    return re.findall(r'\[[0-9]+\]|[Do01]|\|end|V|P|X|\(|\)',side)
for line in open('laws.txt'):
    lhs,rhs=line.strip().split(' = ')
    if 'end' in lhs: continue
    op=lhs[0]; inn=[t for t in parse(lhs[2:-1]) if t not in('X',)]
    out=parse(rhs); lets=[]; i=0
    while i<len(out) and out[i] not in('V','P','X'): lets.append(out[i]); i+=1
    calls=out[i:].count('V'); port=out[i:].count('P')
    Ai,Bi=comp(inn); Ao,Bo=comp(lets)
    call_in = 7 if op=='V' else 0   # the incoming call itself is credited +7 at entry
    dA=Ao-Ai; dB=Bo-Bi+7*Ao*calls - call_in
    print(f"{line.strip():32s} delta = {dA}*a + {dB}   port continues at weight {Ao if port else '-'}")
