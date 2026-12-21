import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Rep, Lin, Blank, Ctx
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
S0=['11011011011011110110111001101101110011','110110111001001101101110010011011011010111111','1111111110010010011011011100100110110111001101101110011','1101101101101111100100100100110110111001101101110011','110110110110111101101110010011011011010111111','111111111001001001101101101101111011011010111111','11011011100100110110111001101101110011','111001001001001101101110010011011011010111111']
def ex(s):
    c=Config.parse(s); tr=[]
    try: run(M,c,lambda c:False,max_moves=500000,trace=tr,rotate=True)
    except TouchContext as e: return str(e),(tr[-1][2] if tr else c)
def items(right):
    out=[]
    for t in right:
        if isinstance(t,(Blank,Ctx)): break
        if isinstance(t,int): out.append(t)
        elif t.n.is_zero(): continue
        elif not t.n.c: out.extend(list(t.word)*t.n.k)
        else: out.append(('R',t.word,t.n))
    return out
def lit(it,i,w): return list(it[i:i+len(w)])==list(w)
def isrep(it,i,w): return i<len(it) and isinstance(it[i],tuple) and it[i][1]==w
def parse(state,right):
    """-> sig, list of (a,b,start_index_bits?) levels, remaining literal bits (the part after the last full parse)"""
    it=items(right); i=0
    if state=='C': sig=('C',None)
    else:
        head=tuple(it[0:2]); i=2; n=Lin(0)
        if lit(it,2,(1,0)) and isrep(it,4,(0,1,0)) and lit(it,5,(0,)):
            n=it[4][2]+1; i=6
        while True:
            if lit(it,i,(1,0,0)): n=n+1; i+=3
            elif isrep(it,i,(1,0,0)): n=n+it[i][2]; i+=1
            else: break
        sig=('Bv' if head==(1,0) else 'Bz' if head==(0,0) else '?', n)
    lv=[]
    while i<len(it):
        if lit(it,i,(1,1)) and isrep(it,i+2,(0,1,1)): it[i:i+3]=[('R',(1,1,0),it[i+2][2]),1,1]
        j0=i; a=Lin(0)
        while True:
            if isrep(it,i,(1,1,0)): a=a+it[i][2]; i+=1
            elif lit(it,i,(1,1)) and isrep(it,i+2,(0,1,1)): it[i:i+3]=[('R',(1,1,0),it[i+2][2]),1,1]
            elif lit(it,i,(1,1,0)) and not lit(it,i,(1,1,0,0)) and (i+3<len(it)): a=a+1; i+=3
            else: break
        if not lit(it,i,(1,1)): i=j0; break
        i+=2; b=Lin(0)
        while True:
            if lit(it,i,(1,0,0)): b=b+1; i+=3
            elif isrep(it,i,(1,0,0)): b=b+it[i][2]; i+=1
            else: break
        lv.append((a,b,j0))
    return sig,lv,it,i
def val(x): return x.k if not x.c else None
def bigl(a,b):
    if val(a) is None or val(b) is None: return True  # symbolic: a = c+k >= 6 assumed
    a,b=val(a),val(b); return a+b-b%2>=6
def bits(it,i): return ''.join(str(x) for x in it[i:]).rstrip('0')
Z0="0 (001)^c+5 0 0 1 0"; Z1="1 0 (010)^c+5 0 1 0 0 1 0"
S=list(S0); k=0; table={}
while k<len(S):
    t=S[k]; k+=1
    for pre,name in ((Z0,'Z0'),(Z1,'Z1')):
        r,c=ex(f"X {pre} A> {' '.join(t)} 0^inf")
        sig,lv,it,iend=parse(STATES[c.state],c.right)
        # Q groups: treat (0,0)x3 (0,m) as one big group if m>=4
        # find first non-big level index; tail = bits from its start
        cut=None; groups=[]; j=0
        while j<len(lv):
            a,b,s=lv[j]
            if j+3<len(lv) and all(val(lv[j+q][0])==0 and val(lv[j+q][1])==0 for q in range(3)) and val(lv[j+3][0])==0 and val(lv[j+3][1]) is not None and val(lv[j+3][1])>=4:
                groups.append(('Q',lv[j+3][1])); j+=4; continue
            if not bigl(a,b): cut=s; break
            groups.append((a,b)); j+=1
        if cut is None: cut=iend
        nt=bits(it,cut)
        if any(isinstance(x,tuple) for x in it[cut:]): nt='SYMBOLIC-TAIL'
        table[(t,name)]=(sig,groups,nt)
        print(S.index(t),name,sig,groups,'->',nt if nt not in S else S.index(nt),c.steps)
        if nt not in S and nt!='SYMBOLIC-TAIL': S.append(nt)
print(len(S),'tails')
for i,t in enumerate(S): print(i,t)
