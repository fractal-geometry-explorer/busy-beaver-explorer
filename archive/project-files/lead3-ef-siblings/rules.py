import random, sys
def parse(s):
    t={}
    for i,row in enumerate(s.split('_')):
        for b in range(2):
            tr=row[3*b:3*b+3]
            t[(chr(65+i),b)]=None if tr[2]=='-' else (int(tr[0]),1 if tr[1]=='R' else -1,tr[2])
    return t
T3 ='1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---'
T4 ='1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---'
G1 ='1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1RF_0RA---'
G2 ='1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LE_0RA---'
def S(n): return '1'+'01'*(n+1)
def D(n): return '1'+'11'*n+'00'
def PL(n): return '10'*(n+4)+'11'*n+S(0)+S(0)
rv=lambda w:w[::-1]
LW=lambda *ws:''.join(w[::-1] for w in ws)
# config: (leftwords tape-order string, state, mode, right string). mode '>' head on right[0]; '<' head on left[-1]
def CfgR(l,r): return (l,'A','>','0100'+r)
def CfgL(l,r): return (l,'B','<','1'+r)
def CfgJ(l,r): return (l,'C','<','100'+r)
def norm(c):
    l,q,m,r=c
    if m=='<': return (l,q,r,1)
    return (l,q,r,0)
def run(tm,c0,c1,maxs=100000):
    L,q,R,o=norm(c0); tgt=norm(c1)
    # tape dict
    pad=60
    lp=''.join(random.choice('01') for _ in range(pad)); rp=''.join(random.choice('01') for _ in range(pad))
    tape=list(lp+L+R+rp); pos=len(lp+L)-o
    TL,TQ,TR,o2=tgt; want=lp+TL+TR+rp; wpos=len(lp+TL)-o2
    for s in range(maxs+1):
        if q==TQ and pos==wpos and ''.join(tape)==want: return s
        if pos<0 or pos>=len(tape): return 'oob'
        tr=tm[(q,int(tape[pos]))]
        if tr is None: return 'halt'
        tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
    return 'nomatch'
X=''  # generic l/r are random pads
rules={
 'right':     lambda n,m,b: (CfgR('',D(n)), CfgR(rv(S(n)),'')),
 'left':      lambda n,m,b: (CfgL(rv(S(n)),''), CfgL('',D(n))),
 'blank':     lambda n,m,b: (CfgR('','000'), CfgL('',D(0)+D(0))),
 'even':      lambda n,m,b: (CfgR('','11'*(1+n)+'00'), CfgL('',D(1+n)+'10')),
 'restart':   lambda n,m,b: (CfgL(LW('111','10'*(1+b)),''), CfgR(LW('10'*(1+b)),'')),
 'collision': lambda n,m,b: (CfgL(rv('001101'),''), CfgJ('', '1111')),
 'leftJ':     lambda n,m,b: (CfgJ(rv(S(n)),''), CfgL('',D(1+n))),
 'turnB':     lambda n,m,b: (CfgL(rv('11'),D(n)), CfgR(rv('10'*(1+n)),'')),
 'turnJ':     lambda n,m,b: (CfgJ(LW('111','10'*b),''), CfgR(LW('10'*(1+b)),'')),
 'finishP':   lambda n,m,b: (CfgL(LW(S(0),'01','10'*(1+b)),''), CfgJ('',D(1+b))),
 'defect0':   lambda n,m,b: (CfgR('','10'+D(0)+'1'+'11'*m+'0'), CfgJ('','1111'+D(m)+'1')),
 'defect1':   lambda n,m,b: (CfgR('','10'+D(1)+'1'+'11'*m+'0'), CfgL('',D(0)+D(0)+D(1+m)+'1')),
 'defect2':   lambda n,m,b: (CfgR('','10'+D(2+n)+'1'+'11'*m+'0'), CfgR(LW(S(0),S(0),'11'*n,'10'*(2+m)),'1')),
 'dblank0':   lambda n,m,b: (CfgR('','10'+D(0)+'00'), CfgR(LW(S(0),'1001'),'')),
 'dblankS':   lambda n,m,b: (CfgR('','10'+D(1+n)+'00'), CfgR(LW(S(0),S(0),'1','11'*n,'10'),'')),
 'paired':    lambda n,m,b: (CfgR('','10'*(2*m)+D(n)), CfgR(LW(S(0),'1101'*m,'10'*n),'')),
 'collide':   lambda n,m,b: (CfgR('','10'+D(0)+D(0)), CfgJ('',D(2)+'10')),
 'pairR':     lambda n,m,b: (CfgR('','10'+D(2+n)+D(2+n)), CfgR(rv(PL(n)),'10')),
}
for name in sys.argv[1:]:
    tm=parse({'T3':T3,'T4':T4,'G1':G1,'G2':G2}[name])
    bad=[]
    for k,f in rules.items():
        res=set()
        for n in range(4):
            for m in range(3):
                for b in range(3):
                    c0,c1=f(n,m,b); r=run(tm,c0,c1); res.add(type(r)==int)
        if res!={True}: bad.append(k)
    print(name,'fail:',bad)
