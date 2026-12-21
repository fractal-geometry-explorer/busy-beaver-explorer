import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Rep, Lin, Blank, Ctx
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
TAILS=['11011011011011110110111001101101110011','11011011010111111','1111111110010010011011011100100110110111001101101110011','1101101101101111100100100100110110111001101101110011','110110110110111101101110010011011011010111111','111111111001001001101101101101111011011010111111','110110111001101101110011']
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
def take_lit(it,i,w):
    return list(it[i:i+len(w)])==list(w)
def parse(state,right):
    it=items(right)
    i=0
    if state=='C': sig=('C',None)
    else:
        head=tuple(it[0:2]); i=2
        n=Lin(0)
        while True:
            if take_lit(it,i,(1,0,0)): n=n+1; i+=3
            elif i<len(it) and isinstance(it[i],tuple) and it[i][1]==(1,0,0): n=n+it[i][2]; i+=1
            else: break
        sig=('Bv' if head==(1,0) else 'Bz' if head==(0,0) else '?'+str(head), n)
    levels=[]
    while True:
        rest=''.join(str(x) for x in it[i:]) if all(isinstance(x,int) for x in it[i:]) else None
        if rest is not None and rest.rstrip('0') in TAILS: return sig,levels,TAILS.index(rest.rstrip('0'))
        # 11 (011)^m -> (110)^m 11
        if take_lit(it,i,(1,1)) and i+2<len(it) and isinstance(it[i+2],tuple) and it[i+2][1]==(0,1,1):
            it[i:i+3]=[('R',(1,1,0),it[i+2][2]),1,1]
        a=Lin(0)
        while True:
            if take_lit(it,i,(1,1,0)) and not take_lit(it,i,(1,1,0,0)) or (take_lit(it,i,(1,1,0,1)) ):
                a=a+1; i+=3
            elif i<len(it) and isinstance(it[i],tuple) and it[i][1]==(1,1,0): a=a+it[i][2]; i+=1
            elif take_lit(it,i,(1,1)) and i+2<len(it) and isinstance(it[i+2],tuple) and it[i+2][1]==(0,1,1):
                it[i:i+3]=[('R',(1,1,0),it[i+2][2]),1,1]
            else: break
        if not take_lit(it,i,(1,1)): return sig,levels,'FAIL@'+str(it[i:i+12])
        i+=2
        b=Lin(0)
        while True:
            if take_lit(it,i,(1,0,0)): b=b+1; i+=3
            elif i<len(it) and isinstance(it[i],tuple) and it[i][1]==(1,0,0): b=b+it[i][2]; i+=1
            else: break
        levels.append((a,b))
Z0="0 (001)^c+5 0 0 1 0"; Z1="1 0 (010)^c+5 0 1 0 0 1 0"
res={}
for i,t in enumerate(TAILS):
    b=' '.join(t)
    for pre,name in (('', 'T'),(Z0,'Z0'),(Z1,'Z1')):
        r,c=ex(f"X {pre} A> {b} 0^inf")
        p=parse(STATES[c.state],c.right)
        res[(i,name)]=p
        print(i,name,p, c.steps)
