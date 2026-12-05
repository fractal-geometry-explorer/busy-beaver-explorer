
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, "..", "..", "..", "..", "tools", "py"))
sys.path.insert(0, _HERE)
import sys,re
from bbtools.symtm import *
from bbtools.machine import Machine
M=Machine.parse("1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC")
VARS=iter('abcdefghijklm')
def runs_to_tape(spec):
    # spec tokens: 'k' literal run length, 'k^e' repeated run, 'N:e' a single run of symbolic length e (Lin string)
    out=[]
    for t in spec.split():
        if t.startswith('N:'): out.append(f"1^{t[2:]} 0")
        elif '^' in t:
            k,e=t.split('^'); out.append(f"({'1'*int(k)}0)^{e}")
        elif t=='R': out.append('R')
        else: out.append('1'*int(t)+'0' if int(t)>0 else '0')
    return ' '.join(out)
def S(c): return ' '.join(map(str,canon(c.left)))+f" {'ABCDEF'[c.state]}> "+' '.join(map(str,canon(c.right)))
def visit(spec,maxm=50000):
    s="0^inf D> 0 "+runs_to_tape(spec)
    if not spec.endswith('R'): s+=" 0^inf"
    c=Config.parse(s); n=[0]; tr=[]
    def stop(cfg):
        n[0]+=1
        return n[0]>1 and cfg.state==3 and canon(cfg.left)==[Blank()]
    try:
        run(M,c,stop,max_moves=maxm,trace=tr,rotate=True)
        return 'ok',c,tr
    except Exception as e: return type(e).__name__+' '+str(e),c,tr
# decode canonical right tape into runs (symbolic)
def decode(toks):
    out=[]; cur=Lin(0)
    items=[]
    for t in toks:
        if isinstance(t,int): items.append(t)
        else: items.append(t)
    i=0
    res=[]
    for t in items:
        if isinstance(t,int):
            if t==1: cur=cur+1
            else: res.append(str(cur)); cur=Lin(0)
        elif isinstance(t,Rep):
            w=t.word
            if w.count(0)==1 and w[-1]==0 and all(x==1 for x in w[:-1]):
                if not cur.is_zero(): res.append(str(cur)); cur=Lin(0)   # shouldn't happen
                res.append(f"{len(w)-1}^({t.n})")
            elif all(x==1 for x in w):
                cur=cur+len(w)*t.n
            else:
                res.append(f"[{''.join(map(str,w))}]^({t.n})")
        elif isinstance(t,Blank):
            if not cur.is_zero(): res.append(str(cur))
            res.append('|')
        else: res.append(str(t))
    return ' '.join(res)
if __name__=="__main__":
    r,c,tr=visit(sys.argv[1])
    print(r, len(tr), c.steps)
    print(decode(canon(c.right)))
