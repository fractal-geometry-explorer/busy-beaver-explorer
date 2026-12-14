import re
from emap import E
def stoks(S):
    # S: string; tokenize into D_n (00(10)^n), H_n (0(10)^n, single zero), A_n (bare (10)^n), Z_k (zero runs >2 -> extra), o (1 not followed by 0 or followed by 1)
    out=[]; s=S
    while s:
        m=re.match(r"(0*)((?:10)*)",s)
        z=len(m.group(1)); a=len(m.group(2))//2
        if z==0 and a==0:
            out.append("o"); s=s[1:]; continue
        if z>2: out.append("Z%d"%(z-2)); z=2
        out.append({0:"A",1:"H",2:"D"}[z]+str(a))
        s=s[m.end():]
    return " ".join(out)
def unt(toks):
    s=""
    for t in toks.split():
        if t=="o": s+="1"
        elif t[0]=="Z": s+="0"*int(t[1:])
        else: s+={"A":"","H":"0","D":"00"}[t[0]]+"10"*int(t[1:])
    return s
def ES(Stoks):
    S=unt(Stoks)
    r=E("0"+S)
    if len(r)<3: return r
    assert r[1][0]=="0"
    return r[0], stoks(r[1][1:]), r[2]
