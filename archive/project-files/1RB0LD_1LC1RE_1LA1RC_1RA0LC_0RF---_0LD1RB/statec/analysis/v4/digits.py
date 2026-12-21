import sys
sys.path.insert(0,'/tmp/w/statec/eng')
from engine import Q0,W,push
INV={v:k for k,v in Q0.items()}
def parse_digits(runs):
    """runs: right list after the W^k front block. Returns (digits[(p,n)], rest)"""
    out=[]; i=0
    while i<len(runs):
        w,n=runs[i]
        if w in INV and n==1:
            p=INV[w]; m=0
            if i+1<len(runs) and runs[i+1][0]==W: m=runs[i+1][1]; i+=1
            out.append((p,m)); i+=1
        else: break
    return out,runs[i:]
def bcfg(c):
    """for a .b-ready config (state 3,R; right list = W^k digits...) return k,digits,rest"""
    r=c[1]
    if r and r[0][0]==W: k=r[0][1]; r=r[1:]
    else: k=0
    d,rest=parse_digits(r)
    return k,d,rest
