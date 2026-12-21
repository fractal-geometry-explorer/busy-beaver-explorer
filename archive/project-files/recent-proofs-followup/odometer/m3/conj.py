import itertools,sys
def parse(m):
    t={}
    for i,g in enumerate(m.split('_')):
        for y in (0,1):
            s=g[3*y:3*y+3]
            t[(i,y)]=None if s[2]=='-' else (int(s[0]),s[1],ord(s[2])-65)
    return t
def conj(a,b):
    A,B=parse(a),parse(b); out=[]
    for perm in itertools.permutations(range(6)):
        for mir in (0,1):
            ok=True
            for q in range(6):
                for y in (0,1):
                    x=A[(q,y)]; z=B[(perm[q],y)]
                    if (x is None)!=(z is None): ok=False;break
                    if x is None: continue
                    d=x[1] if not mir else ('L' if x[1]=='R' else 'R')
                    if (x[0],d,perm[x[2]])!=z: ok=False;break
                if not ok: break
            if ok: out.append((perm,mir))
    return out
for m in sys.argv[2:]:
    r=conj(m,sys.argv[1]); print(m, [( 'start A->'+chr(65+p[0]), 'mirror' if mi else 'same') for p,mi in r])
