TMS='1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD'
def parse(tm=TMS):
    T={}
    for i,g in enumerate(tm.split('_')):
        for b in (0,1):
            t=g[3*b:3*b+3]
            T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
    return T
T=parse()
def call(w, pre='01', state='F', maxsteps=10**7, exitpos=None):
    """run from pre F> w 0^inf until head leaves left of pre. returns (state, pre_after, w_after, steps)"""
    tape={}
    for i,c in enumerate(pre): tape[i-len(pre)]=int(c)
    for i,c in enumerate(w): tape[i]=int(c)
    pos=0; s=state; n=0
    while pos>=-len(pre):
        b=tape.get(pos,0); tr=T[(s,b)]
        if tr is None: return ('HALT',None,None,n)
        tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; n+=1
        if n>maxsteps: return ('TIMEOUT',None,None,n)
    hi=max(tape)
    pa=''.join(str(tape.get(i,0)) for i in range(-len(pre),0))
    wa=''.join(str(tape.get(i,0)) for i in range(0,hi+1)).rstrip('0')
    return (s,pa,wa,n)
