# Per-round ledger for 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE (run from py/roundmodel, needs kw.txt).
# For every round r it prints: r, stop (0/1), ovf (calls that reached the end word 01), endev (port events at the
# end), Phi = #digits - #D at the start of the round (fragment-free), |B|, fragments left, end word,
# log2(p/7) before the round, g = (p'-p)/7 (no stop) or (p'-p/8)/7 (stop), restarts V([01] D X), port calls.
#   python3 rounds.py 2500 > rounds.txt
import sys, math, collections, model
from fractions import Fraction as Fr
from model import *
DIG=('000','010'); ENDS=('01','001','011','0111'); M={'1110':'D','01110':'o','000':'0','010':'1'}
STOPS=('P_010_010','P_010_000_010','V_0_010')          # P(1 1 X), P(1 0 1 X), V([0] 1 X)
st=collections.Counter(); olaw=model.law
def applyP2(toks):
    o,ops,n=olaw('P',toks)
    st['P']+=1; st['P_'+'_'.join(toks[:n])+('|e' if n==len(toks) else '')]+=1
    return o+model.applyops(ops,toks[n:])
def applyV2(k,toks):
    toks=list(toks); i=0
    while k>0:
        t=toks[i]
        if t=='1110': k*=2; i+=1; continue
        if t=='01110': i+=1; continue
        if t in DIG and i<len(toks)-1:
            b=1 if t=='010' else 0; v=b+k; toks[i]=BIT[v%2]; k=v//2; i+=1; continue
        o,ops,n=olaw('V',toks[i:]); key=tuple(toks[i:i+n])
        if key==('01',): st['ovf']+=1
        if key[:2]==('01','1110'): st['restart']+=1
        st['V_'+'_'.join(key)]+=1
        toks=toks[:i]+o+model.applyops(ops,toks[i+n:]); k-=1
    return toks
model.applyV=applyV2; model.applyP=applyP2
def price(Z):   # Long49 price, right to left: end 01 -> 3, digit b -> 2a+4+7b, D -> a/2, o -> a
    p=Fr(3)
    for x in reversed(Z[:-1]):
        if x=='1110': p=p/2
        elif x=='01110': pass
        elif x=='000': p=2*p+4
        elif x=='010': p=2*p+11
        else: return None
    return p
def Blen(Z):
    j=len(Z)-1
    while j>0 and Z[j-1] in DIG: j-=1
    return len(Z)-1-j
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[0][4:])
for r in range(int(sys.argv[1])):
    st.clear(); p0=price(Z); n0=Blen(Z)
    Phi=sum(x in DIG for x in Z)-sum(x=='1110' for x in Z)
    Z=applyP2(Z); Z=tok(''.join(Z).rstrip('0'))
    p1=price(Z); stop=sum(st[k] for k in STOPS)
    endev=sum(v for k,v in st.items() if k.startswith('P_') and k.endswith('|e'))+st['V_0_01']
    frag=sum(x not in M for x in Z[:-1])
    if p0 is None or p1 is None: g=lp='-'
    else: g=float(((p1-p0) if not stop else (p1-p0/8))/7); lp=round(math.log2(p0/7),4)
    print(r,stop,st['ovf'],endev,Phi,n0,frag,Z[-1],lp,g,st['restart'],st['P'],flush=True)
