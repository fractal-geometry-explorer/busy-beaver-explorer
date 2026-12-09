"""Chain (WF) and right-counter parsers, as in c/settle.c and Chain.lean."""
# grammar parsers mirroring c/settle.c
LW=[("1000","1010"),("0110",),("0100","0101"),("1",),("0001","0101"),("101",),("1101",)]
GK=[(0,1),(2,3),(4,5),(4,6)]; GN=[(0,1),(1,2),(2,3),(3,0)]
def lparse(tape,lo,e,st0=0):
    """parse cells lo..e right-to-left; return (remainder length, best i)"""
    n=e-lo+1; reach=[0]*(n+9); reach[0]=1<<st0; best=0
    for i in range(n+1):
        if not reach[i]: continue
        best=i
        for st in range(4):
            if reach[i]>>st&1:
                for a in range(2):
                    kd=GK[st][a]
                    for w in LW[kd]:
                        L=len(w)
                        if i+L>n: continue
                        if all(tape.get(e-i-L+1+k,0)==int(w[k]) for k in range(L)): reach[i+L]|=1<<GN[st][a]
    return n-best
def rparse(tape,st,hi):
    i=st; nx=nt=0
    g=lambda j: tape.get(j,0)
    while i<=hi:
        w4=''.join(str(g(i+k)) for k in range(4)); w3=w4[:3]
        if w4=='1010' and i+4<=hi+1: i+=4; nx+=1; continue
        if w3 in ('010','110','100') and i+3<=hi+1: i+=3; nt+=1; continue
        break
    return hi-i+1, i
def lparse_tokens(tape,lo,e,st0=0):
    """greedy-by-DP parse returning tokens nearest-first for the longest parse"""
    n=e-lo+1; reach=[dict() for _ in range(n+9)]; reach[0][st0]=None; best=0
    names={0:'d0',1:'M',2:'d1',3:'X1',4:'d2',5:'X2',6:'P'}
    for i in range(n+1):
        if not reach[i]: continue
        best=i
        for st in list(reach[i]):
            for a in range(2):
                kd=GK[st][a]
                for w in LW[kd]:
                    L=len(w)
                    if i+L>n: continue
                    if all(tape.get(e-i-L+1+k,0)==int(w[k]) for k in range(L)):
                        ns=GN[st][a]
                        if ns not in reach[i+L]: reach[i+L][ns]=(i,st,names[kd]+':'+w)
    # backtrack
    i=best; st=next(iter(reach[i])); toks=[]
    while reach[i][st] is not None:
        pi,pst,tk=reach[i][st]; toks.append(tk); i,st=pi,pst
    return n-best, toks[::-1]


# WF grammar of Chain.lean (state = protocol the next region answers), optionally with extra words
WFG = {0: [('d0', ('1000', '1010'), 0), ('M', ('0110',), 1)],
       1: [('d1', ('0100', '0101'), 1), ('X1', ('1',), 2)],
       2: [('d2', ('0001', '0101'), 2), ('X2', ('101',), 2), ('P', ('1101',), 0)]}


def wf_tokens(tape, lo, e, st0=0, extra=()):
    """longest WF parse of cells lo..e read right to left; extra: (state, name, word, next) items.
    Returns (cells left over, tokens nearest first)."""
    G = {k: list(v) for k, v in WFG.items()}
    for st, name, w, nx in extra:
        G[st].append((name, (w,), nx))
    n = e - lo + 1
    reach = [dict() for _ in range(n + 9)]
    reach[0][st0] = None
    best = 0
    for i in range(n + 1):
        if not reach[i]:
            continue
        best = i
        for st in list(reach[i]):
            for name, ws, nx in G[st]:
                for w in ws:
                    L = len(w)
                    if i + L > n:
                        continue
                    if all(tape.get(e - i - L + 1 + k, 0) == int(w[k]) for k in range(L)):
                        if nx not in reach[i + L]:
                            reach[i + L][nx] = (i, st, name + ':' + w)
    i = best
    st = next(iter(reach[i]))
    toks = []
    while reach[i][st] is not None:
        pi, pst, tk = reach[i][st]
        toks.append(tk)
        i, st = pi, pst
    return n - best, toks[::-1]
