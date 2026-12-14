from model import tm
import itertools
# Carry automaton: head in C on the last cell of the left word w (Arr w R). Determine outcome
# reading only w (R unknown, never read). Outcome 'stop': head reaches cell b (= first cell of 0>>R) in A.
# 'cont': head in C at q<b-1 with tape[q+1]==0, i.e. Arr again further left.
def analyse(w,maxn=400):
    n0=len(w); tape={i:int(c) for i,c in enumerate(w)}; b=n0  # cell b holds 0 (the '0 >>' of Arr)
    tape[b]=0
    p=n0-1; s='C'
    for n in range(maxn):
        if p<0: return 'need'           # needs more of L
        if p>b: return ('readsR',)
        if n>0 and s=='A' and p==b: return ('stop',''.join(str(tape[i]) for i in range(n0)),n)
        if n>0 and s=='C' and p<n0-1 and tape.get(p+1)==0:
            return ('cont',p,''.join(str(tape[i]) for i in range(p+1,n0)),n)
        r=tape[p]; tr=tm[(s,r)]
        if tr is None: return ('HALT',)
        w_,d,ns=tr; tape[p]=w_; p+=d; s=ns
    return ('loop',)
rules=[]
def explore(suffix):
    r=analyse(suffix)
    if r=='need':
        for c in '01': explore(c+suffix)
    else: rules.append((suffix,r))
explore('')
for s,r in sorted(rules,key=lambda x:len(x[0])): print(repr(s),r)
