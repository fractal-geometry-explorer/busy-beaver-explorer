# TM10-convention abstract model and direct simulator for T
TT={}
T="1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---"
for i,s in enumerate(T.split('_')):
    for r in (0,1):
        p=s[3*r:3*r+3]
        if p[2]!='-': TT[('ABCDEF'[i],r)]=(int(p[0]),1 if p[1]=='R' else -1,p[2])
def dstr(d):
    k,u,v=d
    return '10'*u+('' if k else '00')+'01'*v
def Kstr(ds,a,b,top='1001'):
    # ds LSB first
    return top+''.join(dstr(d) for d in reversed(ds))+'10'*a+'000'+'10'*b
def run_to_K(s, maxsteps=10**7):
    """s: left-of-head string, head on blank right, state B. Run to next K config: state B, head right of all visited, left ends with 000(10)^b."""
    import re
    tape=dict(enumerate(map(int,s))); h=len(s); q='B'; hi=h; steps=0
    while steps<maxsteps:
        r=tape.get(h,0)
        if (q,r) not in TT: return ('HALT',steps)
        w,m,q2=TT[(q,r)]; tape[h]=w; h+=m; q=q2; steps+=1
        if h>hi: hi=h
        if q=='B' and h>=hi and all(tape.get(j,0)==0 for j in range(h,hi+1)):
            lo=min(j for j in tape if tape[j]) 
            st=''.join(str(tape.get(j,0)) for j in range(lo,h))
            if re.search(r'000(10)*$',st): return (st,steps)
    return ('TIMEOUT',steps)

def dstrZ(d):
    k,u,v=d[:3]; z=len(d)>3 and d[3]
    s='10'*u+('' if k else '00')+'01'*v
    if z: s=s[:-1]+'01'   # extra 0 before last 1 : ...0 1 -> ...0 0 1
    return s
def KstrZ(ds,a,b,top='1001'):
    return top+''.join(dstrZ(d) for d in reversed(ds))+'10'*a+'000'+'10'*b
