import itertools
def parse(tm):
    g=tm.split('_'); return [[g[s][3*r:3*r+3] for r in (0,1)] for s in range(6)]
def ren(tr,perm,mir):
    if tr[2]=='-': return '---'
    d=tr[1]
    if mir: d={'L':'R','R':'L'}[d]
    return tr[0]+d+'ABCDEF'[perm[ord(tr[2])-65]]
def dist(a,b):
    A=parse(a); B=parse(b); best=99
    for p in itertools.permutations(range(1,6)):
        perm=(0,)+p
        for mir in (0,1):
            # A's state s maps to B's state perm[s]
            dd=0
            for s in range(6):
                for r in (0,1):
                    x=ren(A[s][r],perm,mir); y=B[perm[s]][r]
                    if x!=y and not (x=='---' and y=='---'): dd+=1
            best=min(best,dd)
    return best
