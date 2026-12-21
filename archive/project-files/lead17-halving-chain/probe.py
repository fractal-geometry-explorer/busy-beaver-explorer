from tok import *
import sys
def T_(s):
    out=[]
    for t in s.split():
        if t[0] in 'DS' and t[1:].isdigit(): out.append((t[0],int(t[1:])))
        else: out.append(('b',t))
    return out
def ts(t):
    k,v=t
    return f'{k}{v}' if k!='b' else v
def probe(mode,L,R,q='A',d=1):
    s=Sim(); s.mode=mode; s.q=q; s.dir=d
    s.L=[('b','X')]+T_(L)  # wall token (never matched)
    s.R=([('b','X')]+T_(R)[::-1])
    W=50
    lt=s.L[1:]; rt=s.R[1:][::-1]
    lb=''.join(map(bits,lt)); rbs=[bits(t) for t in rt]; rb=''.join(rbs)
    mid={'R':'0100','L':'1','J':'100','X':''}[mode]
    pos={'R':len(lb),'L':len(lb)-1,'J':len(lb)-1}.get(mode, len(lb)-(1 if d<0 else 0))
    qq={'R':'A','L':'B','J':'C'}.get(mode,q)
    bnd={}; x=len(lb)+len(mid)
    for i,w in enumerate(rbs): x+=len(w); bnd[x]=i+1
    lbn={}; x=0
    for i,t in enumerate(lt): x+=len(bits(t)); lbn[x]=i+1
    res=s.rawsim(lb+mid+rb,pos,qq,False,False,bnd,lbn)
    n,lp,rp,keep,m2,q2,d2,keepL=res
    if m2=='H': return 'HALT'
    if keep is None: keep=len(rt)
    Lr=(lt[:keepL] if keepL else [])+parse_left(lp if not keepL else '')
    Rr=parse_right(rp)+rt[keep:]
    return f"{' '.join(map(ts,Lr))} [{m2}{'' if m2!='X' else q2+('<' if d2<0 else '>')}] {' '.join(map(ts,Rr))}   ({n} steps)"
if __name__=='__main__':
    for a in sys.argv[1:]:
        m,L,R=a.split('|')
        print(f'{L:>20} [{m}] {R:30} ->', probe(m.strip(),L,R))
