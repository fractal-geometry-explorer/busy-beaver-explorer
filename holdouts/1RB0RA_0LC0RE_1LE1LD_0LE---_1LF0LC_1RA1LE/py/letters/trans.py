"""Cleanup transducer of one letter with a model right side.  Right side R(k): answers its first k B-calls E, then
every B-call C; after its first C it answers E-calls alternately F, C (starting with F) and A-calls F ('Alt').
The letter starts as D_j^x; B-calls from the left until one returns C (the c); then the left sends the cleanup
sequence of value v (v-form c(fag)^r[fa] or A-form c f a^s) and every answer must match.  Prints the value the
right side receives."""
import sys,re
from call import T
S='ABCDEF'
class Right:
    def __init__(s,k): s.k=k; s.dead=False; s.flip=0; s.log=[]
    def call(s,q):
        if q=='B':
            if s.k>0 and not s.dead: s.k-=1; a='E'
            else: s.dead=True; a='C'
        elif q=='E': a='FC'[s.flip]; s.flip^=1
        elif q=='A': a='F'
        else: a='?'
        if s.dead: s.log.append(q+a)
        return a
def run_call(tp,q,R):
    pos=0; st=S.index(q); n=len(tp)
    for _ in range(10**6):
        if pos==n:
            a=R.call(S[st])
            if a=='?': return 'bad'
            st=S.index(a); pos=n-1; continue
        if pos<0: return S[st]
        r=T[(st,tp[pos])]
        if r is None: return 'HALT'
        tp[pos]=r[0]; pos+=r[1]; st=r[2]
    return 'loop'
code={'BC':'c','EF':'f','AF':'a','EC':'g','BE':'n'}
def val(s):
    m=re.fullmatch(r'cf(a*)',s)
    if m and len(m.group(1))>=2: return ('A',2*len(m.group(1))-2)
    m=re.fullmatch(r'c((?:fag)*)(fa)?',s)
    if m: return ('v',2*(len(m.group(1))//3)+(0 if m.group(2) else -1))
    return ('?',s)
def seq_of(form,v):
    if form=='A': s=(v+2)//2; return 'f'+'a'*s
    r=(v+1)//2; e=v%2==0
    return 'fag'*r+('fa' if e else '') if not e else 'fag'*(v//2)+'fa'
def trans(j,x,k,form,v):
    tp=[1,x]+[1]*(2*j-1)+[0]; R=Right(k); n=0
    while True:
        a=run_call(tp,'B',R)
        if a=='E': n+=1; 
        elif a=='C': break
        else: return ('pre',a)
        if n>10**4: return ('nooverflow',)
    want={'f':('E','F'),'a':('A','F'),'g':('E','C')}
    for ch in seq_of(form,v):
        q,exp=want[ch]; a=run_call(tp,q,R)
        if a!=exp: return ('mismatch',ch,a,n)
    return (n, val(''.join(code.get(p,'['+p+']') for p in R.log)), ''.join(map(str,tp)))
if __name__=="__main__":
    j=int(sys.argv[1])
    for x in (0,1):
        for k in range(0,2**(j)+2):
            row=[]
            for form,v in [('v',1),('v',2),('v',3),('v',4),('v',5),('v',6),('v',7),('v',9),('A',4),('A',8),('A',12)]:
                r=trans(j,x,k,form,v)
                row.append(f"{form}{v}->"+(f"{r[1][0]}{r[1][1]}" if isinstance(r[0],int) else str(r)))
            print(j,x,k,'n=',trans(j,x,k,'v',1)[0], ' '.join(row))
