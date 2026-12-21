import random,sys
M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE".split('_')
TR={}
for s,x in enumerate(M):
    for r in (0,1):
        y=x[3*r:3*r+3]
        TR[(s,r)]=None if y[2]=='-' else (int(y[0]),1 if y[1]=='R' else -1,ord(y[2])-65)
def run(tape,h,st=3,lim=200000):
    # tape: dict pos->bit ; run until next D-turn (st==3 reading 0) after at least 1 step
    k=0
    while k<lim:
        r=tape.get(h,0)
        if k>0 and st==3 and r==0: return ('D',tape,h,k)
        t=TR[(st,r)]
        if t is None: return ('halt',tape,h,k)
        tape[h]=t[0]; h+=t[1]; st=t[2]; k+=1
    return ('lim',tape,h,k)
def runs(tape,h):
    ks=[p for p,b in tape.items() if b]
    if not ks: return [],[]
    lo,hi=min(ks),max(ks)
    L=[tape.get(i,0) for i in range(lo,hi+1)]
    return L,h-lo
def rle(a):
    out=[];i=0
    while i<len(a):
        j=i
        while j<len(a) and a[j]==a[i]: j+=1
        out.append((a[i],j-i)); i=j
    return out
