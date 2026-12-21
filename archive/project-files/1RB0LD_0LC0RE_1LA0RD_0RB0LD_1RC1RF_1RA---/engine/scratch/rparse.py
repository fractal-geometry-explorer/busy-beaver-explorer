"""Right side parse: from cell B+3 on, words T0..T2 (3 cells) and X=1010 (4 cells). Returns (list, consumed)."""
import functools, sys
TW={'100':'t','010':'u','110':'v'}  # values unknown yet: label
def rparse(s):
    n=len(s); i=0; out=[]
    # greedy with lookahead: try T then X; use DP to maximise
    best=[None]*(n+1); best[n]=(0,None)
    for i in range(n-1,-1,-1):
        b=(0,None)
        if s[i:i+3] in TW and best[i+3] is not None and i+3<=n: b=max(b,(3+best[i+3][0],'T'+s[i:i+3]))
        if s[i:i+4]=='1010' and i+4<=n: b=max(b,(4+best[i+4][0],'X'))
        best[i]=b
    i=0
    while i<n and best[i][1]:
        w=best[i][1]; out.append(w); i+= 4 if w=='X' else 3
    return out,i
