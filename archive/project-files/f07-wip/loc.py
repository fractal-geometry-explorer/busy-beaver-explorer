from sim import parse
def local(m, left, st, right, d=1, maxsteps=100000):
    """tape = left + right, head on first cell of right (d=1) or last cell of left (d=-1). run until head leaves the window.
    returns (exit side, state, tape string, steps)"""
    T=parse(m); tape=[int(c) for c in left+right]; pos=len(left) if d==1 else len(left)-1; s='ABCDEF'.index(st)
    for k in range(maxsteps):
        if pos<0: return ('L','ABCDEF'[s],''.join(map(str,tape)),k)
        if pos>=len(tape): return ('R','ABCDEF'[s],''.join(map(str,tape)),k)
        t=T[(s,tape[pos])]
        if t is None: return ('HALT','ABCDEF'[s],''.join(map(str,tape[:pos]))+'['+''.join(map(str,tape[pos:])),k)
        tape[pos]=t[0];pos+=t[1];s=t[2]
    return ('TIMEOUT',)
if __name__=='__main__':
    M='1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---'
    S=lambda m:'1'+'01'*m
    for st in 'ABCDEF':
        for m in range(0,6):
            print(st,m,local(M,'',st,S(m)), local(M,'',st,S(m)+'1'))
