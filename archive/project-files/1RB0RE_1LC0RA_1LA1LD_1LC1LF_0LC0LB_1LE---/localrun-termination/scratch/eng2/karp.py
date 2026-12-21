import re
def weight(k):
    w=0
    if k.startswith('Ptok1'): w-=2
    if k.startswith('Ptok2'): w-=3
    m=re.search(r'fold(\d+)',k)
    if m: w+=int(m.group(1))
    return w
def max_mean_cycle(n, edges):
    # Karp on each node set; edges (a,b,w)
    import math
    NEG=-10**18
    D=[[NEG]*n for _ in range(n+1)]
    for v in range(n): D[0][v]=0
    for k in range(1,n+1):
        for a,b,w in edges:
            if D[k-1][a]>NEG and D[k-1][a]+w>D[k][b]: D[k][b]=D[k-1][a]+w
    best=None
    for v in range(n):
        if D[n][v]==NEG: continue
        m=min((D[n][v]-D[k][v])/(n-k) for k in range(n) if D[k][v]>NEG)
        best=m if best is None else max(best,m)
    return best
