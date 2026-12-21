import itertools,sys
def parse(s):
    return [[r[0:3],r[3:6]] for r in s.split('_')]
T4=parse("1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---")
def tr(m,perm,mirror):
    # perm: new index of old state i
    out=[None]*6
    for i in range(6):
        row=[]
        for t in m[i]:
            if t[0]=='-': row.append('---'); continue
            d=t[1]
            if mirror: d={'L':'R','R':'L'}[d]
            row.append(t[0]+d+'ABCDEF'[perm['ABCDEF'.index(t[2])]])
        out[perm[i]]=row
    return out
for name in sys.argv[1:]:
    M=parse(name); best=[]
    for perm in itertools.permutations(range(6)):
        for mir in (0,1):
            X=tr(M,perm,mir)
            diff=[(('ABCDEF'[q])+str(b),X[q][b],T4[q][b]) for q in range(6) for b in range(2) if X[q][b]!=T4[q][b]]
            best.append((len(diff),perm,mir,diff,'_'.join(''.join(r) for r in X)))
    best.sort(key=lambda x:x[0])
    for b in best[:2]: print(name,b[0],'start->'+'ABCDEF'[b[1][0]],'mirror' if b[2] else '',b[3],b[4])
