"""Word languages as DFAs reading from the far (blank) end toward the head: (delta, accepting, states, dead)."""
def runlang(good_inner, good_last, mod, single_zero=True):
    S={}; Q=[]
    def sid(x):
        if x not in S: S[x]=len(Q); Q.append(x)
        return S[x]
    sid('B'); delta=[]
    def step(x,b):
        if x=='X': return 'X'
        if x=='B': return 'B' if b==0 else ('L',1)
        if x[0]=='L':
            if b==1: return ('L',x[1]%mod+1)
            return ('S',) if (x[1]%mod) in good_last else 'X'
        if x[0]=='S': return ('R',1) if b==1 else 'X'
        if x[0]=='R':
            if b==1: return ('R',x[1]%mod+1)
            return ('S',) if (x[1]%mod) in good_inner else 'X'
    i=0
    while i<len(Q):
        x=Q[i]; delta.append([sid(step(x,0)),sid(step(x,1))]); i+=1
    acc={S[x] for x in Q if x not in ('X','B') and ((x[0]=='R' and x[1]%mod in good_inner) or (x[0]=='L' and x[1]%mod in good_last))}
    dead={S['X']} if 'X' in S else set()
    return delta,acc,Q,dead
LANGS={'L1': lambda: runlang({1,2},{2},4)}
