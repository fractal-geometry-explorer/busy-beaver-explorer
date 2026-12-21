# symbolic explorer with W/V pretty printing
import sys, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
sys.path.insert(0,'/root/w')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Blank, Rep, Ctx, prove, ProofError, tokens
from ex2 import rle
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
MS='1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---'

def wv(s):
    """W/V notation -> symtm string. tokens: W^e, V^e, Wn, Vn (literal count), bits, names, 0^inf, X>."""
    out=[]
    for t in s.split():
        m=re.fullmatch(r'([WV])\^?\(?([^)]*)\)?',t)
        if m and (t[1:2]=='^' or t[1:].isdigit()):
            w='110' if m.group(1)=='W' else '100'
            e=m.group(2)
            if e.isdigit(): out.append(' '.join(w*int(e)) if int(e)>0 else '')
            else: out.append(f'({w})^{e}')
        else: out.append(t)
    return ' '.join(x for x in out if x)

def _eval(tks, vals):
    bits=[]; ctx=[]
    for t in tks:
        if isinstance(t,Rep):
            n=t.n.subs(vals)
            bits.append(''.join(map(str,t.word))*n)
        elif isinstance(t,Ctx): bits.append(' |'+t.name+'| ')
        elif isinstance(t,Blank): pass
        else: bits.append(str(t))
    return ''.join(bits)
def evlin(l, vals):
    s=str(l)
    return eval(s.replace('^','**'), {}, dict(vals))
def pp_side(tks, right=True):
    vs=set()
    for t in tks:
        if isinstance(t,Rep): vs|=t.n.vars()
    vs=sorted(vs)
    base={v:40+13*i for i,v in enumerate(vs)}
    def R(vals):
        b=_eval(tks,vals)
        parts=re.split(r'( \|\w+\| )',b)
        out=[]
        for p in parts:
            if p.startswith(' |'): out.append(p.strip(' |'))
            elif p: out.extend(rle(p).split())
        return out
    r0=R(base); rs=[R({**base, v:base[v]+1}) for v in vs]
    if any(len(r)!=len(r0) for r in rs): return ' '.join(r0)+'  [unstable]'
    out=[]
    for i,t in enumerate(r0):
        m=re.fullmatch(r'([WV])(\d+)',t)
        if not m: out.append(t); continue
        n0=int(m.group(2)); coefs={}
        for v,r in zip(vs,rs):
            m2=re.fullmatch(r'([WV])(\d+)',r[i]); d=int(m2.group(2))-n0
            if d: coefs[v]=d
        c=n0-sum(coefs[v]*base[v] for v in coefs)
        if not coefs: out.append(t); continue
        e='+'.join((f'{k}*{v}' if k!=1 else v) for v,k in coefs.items())
        if c>0: e+=f'+{c}'
        elif c<0: e+=f'{c}'
        out.append(f'{m.group(1)}^({e})')
    return ' '.join(out)
def pp(c):
    l=pp_side(list(reversed(c.left)))  # left side as written left-to-right
    return l+f' {STATES[c.state]}> '+pp_side(c.right)

def walk(s, N=10, mm=400000, stopstates=('C',), quiet=False):
    c=Config.parse(wv(s)); seen=[]
    def stop(c):
        if len(c.left)==1 and isinstance(c.left[0],Blank) and not c.steps.is_zero() and STATES[c.state] in stopstates:
            seen.append((pp(c),str(c),c.steps)); 
            if not quiet: print('  ',seen[-1][0],' @',c.steps, flush=True)
            return len(seen)>=N
        return False
    tr=[]
    try:
        run(M,c,stop,max_moves=mm,trace=tr,rotate=True); res='STOP'
    except TouchContext as e:
        last=tr[-1][2] if tr else c
        res='TOUCH '+str(e)+' :: '+pp(last)+' @'+str(last.steps)
    except Exception as e: res='ERR '+type(e).__name__+' '+str(e)[:300]
    print(res); return seen

def pr(name, st, en, **kw):
    try:
        txt,f=prove(MS,name,wv(st),wv(en),rotate=True,count_first=True,max_seg=40,max_moves=kw.get('mm',400000)); print('OK',name,f.steps); return txt
    except ProofError as e: print('FAIL',name,str(e)[:600]); return None
if __name__=='__main__':
    walk(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else 10)
