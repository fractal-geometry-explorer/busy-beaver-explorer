import sys,random,subprocess,collections
n=int(sys.argv[1])
G=set()
for fn in ('real.lv','lists.lv'):
    for line in open(fn):
        t=line.split()
        if t[0]!='V': continue
        seq=['S']*(n-1)+t[1:]+['E']
        for i in range(len(seq)-n+1): G.add(tuple(seq[i:i+n]))
print('grams',len(G),file=sys.stderr)
succ=collections.defaultdict(list)
for g in G: succ[g[:-1]].append(g[-1])
def gen(rng,maxlen):
    ctx=('S',)*(n-1); out=[]
    while True:
        ch=succ[ctx]
        if len(out)>maxlen and 'E' in ch: break
        x=rng.choice(ch)
        if x=='E':
            if len(out)>=2: break
            ch2=[c for c in ch if c!='E']
            if not ch2: break
            x=rng.choice(ch2)
        out.append(x); ctx=(ctx+(x,))[1:]
    return out
def ingram(seq):
    s=['S']*(n-1)+seq+['E']
    return all(tuple(s[i:i+n]) in G for i in range(len(s)-n+1))
import pickle; pickle.dump((n,G),open('G%d.pkl'%n,'wb'))
rng=random.Random(int(sys.argv[2])); N=int(sys.argv[3])
with open('gen%d.txt'%n,'w') as f:
    for _ in range(N):
        seq=gen(rng,rng.randint(3,60))
        f.write(' '.join(seq)+'\n')
