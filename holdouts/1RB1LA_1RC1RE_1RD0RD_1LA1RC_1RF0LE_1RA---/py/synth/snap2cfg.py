"""Turn a SNAP line of msimh (head facing right) back into a start configuration, optionally with its longest run of
10101011 replaced by k copies:  python3 snap2cfg.py OUTFILE LOSTEP HISTEP [k ...]  writes base.cfg or kK.cfg."""
import sys,re
def expand(line):
    p=line.split()
    if p[0]=='SNAP': p=p[1:]
    steps=int(p[0]); hd=p[1]; bits=''
    for x in p[2:]:
        if x=='|': bits+='>'; continue
        if '^' in x: w,n=x.split('^'); bits+=w*int(n)
        else: bits+=x
    l,r=bits.split('>')
    return steps,hd,l,r
def pick(fn,lo,hi):
    for line in open(fn):
        if line.startswith('SNAP'):
            s=int(line.split()[1])
            if lo<=s<=hi and line.split()[2].endswith('>'): return expand(line)
W='10101011'
def wrun(l):
    best=None
    for m in re.finditer('(?:%s)+'%W,l):
        if best is None or len(m.group())>len(best.group()): best=m
    return best
if __name__=='__main__':
    fn,lo,hi=sys.argv[1],float(sys.argv[2]),float(sys.argv[3])
    steps,hd,l,r=pick(fn,lo,hi)
    l=l.lstrip('0'); m=wrun(l); print('steps',steps,hd,'wrun',len(m.group())//8,'at',m.start(),'lenL',len(l),'lenR',len(r.rstrip('0')),file=sys.stderr)
    ks=sys.argv[4:]
    if not ks: open('base.cfg','w').write(f'{hd[0]} {len(l)} {l+r}\n')
    for k in ks:
        k=int(k); nl=l[:m.start()]+W*k+l[m.end():]
        open(f'k{k}.cfg','w').write(f'{hd[0]} {len(nl)} {nl+r}\n')
