import itertools,sys
def parse(m):
    rows=m.split('_'); return [[rows[s][3*r:3*r+3] for r in range(2)] for s in range(6)]
def mirror(t): return [[(c[0]+{'L':'R','R':'L'}[c[1]]+c[2]) if c[0]!='-' else c for c in row] for row in t]
def rename(t,perm):  # perm: old->new index, A fixed? allow all
    inv={perm[i]:i for i in range(6)}
    new=[None]*6
    for s in range(6):
        new[perm[s]]=[(c if c[0]=='-' else c[:2]+'ABCDEF'[perm['ABCDEF'.index(c[2])]]) for c in t[s]]
    return new
def norm_halt(c): return '---' if c[0]=='-' else c
def dist(a,b):
    best=99
    for tb in (b,mirror(b)):
        for perm in itertools.permutations(range(6)):
            r=rename(tb,perm)
            d=sum(norm_halt(x)!=norm_halt(y) for s in range(6) for x,y in zip(a[s],r[s]))
            if d<best: best=d
    return best
H=[l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
H=[h for h in H if len(h)==41]
for m in sys.argv[1:]:
    a=parse(m)
    close=[(dist(a,parse(h)),h) for h in H if h!=m]
    print(m,[x for x in sorted(close) if x[0]<=2])
