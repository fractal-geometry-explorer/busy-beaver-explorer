"""Check the Lean statement against the run from blank tape: every checkpoint is parsed as
prefix, row of (digit, block) with markers of set S, the string J, the top marker, the top block and the tail,
and the next checkpoint is compared with the counter rule (the function nxt of lean/Induct.lean).

  python3 py/check_rule.py STEPS FROMSTEP      e.g. 2e7 45000 (about two minutes)
"""
import sys
M='1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---'
TR={}
for s,p in enumerate(M.split('_')):
    for r in range(2):
        t=p[r*3:r*3+3]; TR[(s,r)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
W={'u':'101011','a':'10','v':'111110','1':'1','0':'0','w':'10101011'}
def bits(t):
    o=''
    for x in t.split():
        k,_,n=x.partition('^'); o+=W[k]*int(n or 1)
    return o
def cks(T,lo):
    N=1<<16; tape=[0]*N; pos=N//2; st=0; hi=pos; res=[]
    for k in range(T):
        if st==3 and tape[pos]==0 and pos>hi-1 and all(tape[pos-8:pos]) and tape[pos-9]==0 and not any(tape[pos:pos+4]) and k>lo:
            s=''.join(map(str,tape[:pos])).lstrip('0'); res.append((k,s))
        w,m,n=TR[(st,tape[pos])]; tape[pos]=w; pos+=m; st=n
        if pos>hi: hi=pos
    return res
U='101011'
S=[bits(x) for x in ['a^7','a^4 u 1^4','a 1^6 a^4','a 1^6 a u 1^4']]
T=[bits(x) for x in ['a^4 u a^4','a^4 u a u 1^4','a^2 u 1^4 a^5','a^2 u 1^4 a^2 u 1^4']]
J=bits('a 1^6 a u a 1^8 u a 1^6 a 1^8 a^2 u 1^6')
def blk(s):
    n=0
    while s.endswith(U): s=s[:-6]; n+=1
    return s,n
def parse(s):
    if not s.endswith('10'+'1'*8): return None
    s=s[:-10]; s,N=blk(s)
    for d in (3,2,1,0):
        if s.endswith(T[d]): s=s[:-len(T[d])]; break
    else: return None
    if not s.endswith(J): return None
    s=s[:-len(J)]; row=[]
    while True:
        s2,n=blk(s)
        for e in (3,1,2,0):
            if s2.endswith(S[e]): break
        else: break
        row.append((e,n)); s=s2[:-len(S[e])]
    return s,row,d,N
def nxt(row):
    if not row: return None
    (d,n),r=row[0],row[1:]
    if d==0: return [(1,n+1)]+r
    if d==1: return [(2,n+2)]+r
    if d==2: return [(3,n+1)]+r
    if not r: return None
    e,m=r[0]
    if m==0: return {0:[(0,n+2),(1,0)]+r[1:],1:[(0,n+2),(2,1)]+r[1:]}.get(e)
    x=nxt([(e,m-1)]+r[1:]); return None if x is None else [(0,n+2)]+x
def rule(p):
    pre,row,d,N=p
    if d<3: return pre,row,d+1,N+(1 if d==1 else 0)
    (e,m),r=row[0],row[1:]
    if m==0: return None
    x=nxt([(e,m-1)]+r); return None if x is None else (pre,x,0,N+1)
c=cks(int(float(sys.argv[1])),int(float(sys.argv[2])))
ok=bad=skip=carry=deep=0
for (k1,a),(k2,b) in zip(c,c[1:]):
    pa,pb=parse(a),parse(b)
    if pa is None or pb is None: skip+=1; continue
    pr=rule(pa)
    if pr is None: skip+=1; continue
    # the stock: compare after re-parsing the predicted tape, so that a^7 taken from the prefix counts
    def render(p):
        pre,row,d,N=p; s=pre
        for e,n in reversed(row): s+=S[e]+U*n
        return s+J+T[d]+U*N+'10'+'1'*8
    if render(pr)==b: ok+=1; carry+=pa[2]==3; deep=max(deep,len(pa[1]))
    else: bad+=1; print('MISMATCH at step',k1)
print('checkpoints',len(c),'trips agreeing',ok,'of which carries',carry,'mismatches',bad,'not parsed',skip,'longest row',deep)
