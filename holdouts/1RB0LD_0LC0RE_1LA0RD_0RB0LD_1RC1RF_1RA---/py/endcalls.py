"""Calls into a left-end tape (the Call/Q0/Q1/Q2 of lean/ChainRules.lean, simulated).  Strings are nearest-the-head-first.
python3 py/endcalls.py  prints what repeated calls of each protocol do to a blank left end."""
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A')}
def call(L,s,maxs=10**6):
    """L: string nearest-head-first; returns (L', s') or None"""
    tape={-1-i:int(c) for i,c in enumerate(L)}
    p=-1
    for _ in range(maxs):
        c=tape.get(p,0)
        if (s,c) not in T: return 'HALT'
        w,m,s=T[(s,c)]; tape[p]=w; p+=m
        if p==0:
            lo=min(tape); out=''.join(str(tape.get(-1-i,0)) for i in range(-1-lo+1))
            return out.rstrip('0'), s
    return None
def strip(L): return L.rstrip('0')
def Q0(L):
    a=call(L,'D')
    if a!=(strip(L),'B'): return None
    b=call(L,'C')
    if b is None or b=='HALT': return None
    if b[1]=='E': return b[0]
    if b[1]=='B':
        c=call(b[0],'C')
        if c and c!='HALT' and c[1]=='E': return c[0]
    return None
def Q1(L):
    a=call(L,'A')
    if a is None or a=='HALT': return None
    if a[1]=='B': return a[0]
    if a[1]=='D':
        L1=a[0]; b=call(L1,'D')
        if b!=(L1,'B'): return None
        c=call(L1,'C')
        if not c or c=='HALT' or c[1]!='D': return None
        d=call(c[0],'A')
        if d and d!='HALT' and d[1]=='B': return d[0]
    return None
def Q2(L):
    a=call(L,'A'); b=call(L,'D')
    if a and b and a!='HALT' and a==b and a[1]=='C': return a[0]
    return None
Q={0:Q0,1:Q1,2:Q2}
if __name__=='__main__':
    import sys
    for k in (0,1,2):
        L=''
        seq=[]
        for n in range(12):
            L2=Q[k](L)
            seq.append(L2)
            if L2 is None: break
            L=L2
        print('Q%d from blank:'%k, seq)
