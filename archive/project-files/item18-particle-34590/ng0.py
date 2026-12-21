import random,collections,sys
from ngtest import *
k=int(sys.argv[1]);T=int(sys.argv[2]); random.seed(int(sys.argv[3])); fn=sys.argv[4]
G=set()
for ln in open(fn).read().split('\n')[50:]:
    if ':' in ln: G|=grams(word(toks_of_line(ln),T),k)
print('G',len(G))
succ=collections.defaultdict(list)
for g in G: succ[g[:-1]].append(g[-1])
starts=[g for g in G if g[0]=='^']; new=collections.Counter(); ex={}
for t in range(int(sys.argv[5])):
    w=list(random.choice(starts))
    while w[-1]!='$' and len(w)<100:
        nx=succ.get(tuple(w[-(k-1):]))
        if not nx: break
        w.append(random.choice(nx))
    if w[-1]!='$': continue
    toks=[]
    for x in w[1:-1]:
        if x[0]=='b':
            m=int(x[1:]); m= m+random.choice([0,0,1,2,3,5,9]) if m==T else m; toks.append(str(m))
        else: toks.append('.'+x[1:])
    r=bounce(toks)
    if isinstance(r,str): new[r]+=1; continue
    for g in grams(word(r,T),k)-G:
        new[g]+=1
        if g not in ex or len(toks)<len(ex[g][0].split()): ex[g]=(' '.join(toks),' '.join(r))
for g,v in new.most_common(25): print(v,g,ex.get(g))
