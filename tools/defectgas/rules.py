# rules: from a list of episode layouts (nearprog output) tabulate the rewriting rules on the list of domains:
# for consecutive episodes, the part of the list that changed (after the lattice), with the first comb that only
# shrank written as c -> c-d.   usage: python3 rules.py FILE
import sys,re,collections
from dom import parse
rows=[]
for l in open(sys.argv[1]):
    h,_,b=l.partition(' | ')
    if not b: continue
    toks=parse(b.strip())
    # drop lattice token(s) and anything before
    i=max(j for j,t in enumerate(toks[:3]) if t.startswith('L'))
    rows.append((int(toks[i][1:]),toks[i+1:],h))
tab=collections.OrderedDict()
for (k1,a,h1),(k2,b,h2) in zip(rows,rows[1:]):
    # common suffix
    n=0
    while n<len(a) and n<len(b) and a[-1-n]==b[-1-n]: n+=1
    la,lb=a[:len(a)-n],b[:len(b)-n]
    d=''
    if la and lb and la[-1][0]=='C' and lb[-1][0]=='C':
        d=' c->c-%d'%(int(la[-1][1:])-int(lb[-1][1:])); cv=int(la[-1][1:]); la=la[:-1]+['C(c)'];lb=lb[:-1]+['C(c..)']
    else: cv=None
    key=' '.join(la)+'  =>  '+' '.join(lb)+d
    tab.setdefault(key,[]).append((h1.split()[0],cv,k2-k1))
for k,v in tab.items(): print('%3d x  %s   [episodes %s; c values %s]'%(len(v),k,','.join(x[0] for x in v[:6]),','.join(str(x[1]) for x in v[:6])))
