import subprocess, os, sys, collections, itertools
ACC='/tmp/t26/acc4'
PREFIX=[(364,14),(4,3)]
BIG=20
def tape(tokens, end_last=True):
    s='0'
    for i,(x,p) in enumerate(tokens):
        s+='1'*(x+1)+'0'+'10'*p
        if not (end_last and i==len(tokens)-1): s+='0'
    return s
def parse(line):
    r=line.split('|',1)[1].strip()
    toks=[]
    for w in r.split():
        w=w.replace('|end','')
        if '+0^' in w: return None
        if w.startswith('?') or w.startswith('END'): return None
        x,p=w.split('.'); toks.append((int(x),int(p)))
    return toks
def step(active, rest, X=100000):
    """active=(y), rest=tokens after active segment. returns (steps, k, tokens after) after one batch"""
    toks=PREFIX+[(X,active)]+rest
    init=tape(toks)
    fn='/tmp/t26/init_%d.txt'%os.getpid(); open(fn,'w').write(init)
    out=subprocess.run([ACC,'1e30'],env=dict(os.environ,INITF=fn,NB='1',LOG='1'),capture_output=True,text=True).stdout
    S=[l for l in out.split('\n') if l.startswith('S')]
    if 'HALT' in out: return 'HALT'
    if not S: return None
    tk=parse(S[-1])
    if tk is None: return ('RAW',S[-1][:200])
    return tk
def typ(y,rest):
    return (y,tuple((x, p if p<BIG else None) for x,p in rest))
if __name__=='__main__':
    # demo
    print(step(8,[(0,3),(0,2*187+5),(0,0),(0,187)]))
