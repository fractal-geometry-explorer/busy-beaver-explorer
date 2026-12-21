exec(open('rules.py').read().split("rules={")[0])
import sys
def go(tmn,c0,stopq,maxs=20000,verbose=False):
    T=parse({'T3':T3,'T4':T4,'G1':G1,'G2':G2}[tmn])
    L,q,R,o=norm(c0); pad=200
    tape=['?']*pad+list(L+R)+['?']*pad; pos=pad+len(L)-o; base=pad
    seenE1=False
    for s in range(maxs):
        c=tape[pos]
        if c=='?':
            kn=''.join(tape).strip('?')
            side='L' if pos<base else 'R'
            if side=='L':
                return f'{s} {q} on l-end; right: {"".join(tape[pos+1:]).rstrip("?")!r}'
            return f'{s} {q} on r-start; left: {"".join(tape[:pos]).lstrip("?")!r}'
        sym=int(c)
        if q=='E' and sym==1: seenE1=True
        if False:
            if q=='A' and ''.join(tape[pos:pos+4])=='0100' and 'A' in stopq:
                return f'{s} CfgR  l={"".join(tape[pad:pos]).lstrip("?")!r} r={"".join(tape[pos+4:]).rstrip("?")!r} lctx_from={min(i for i in range(len(tape)) if tape[i]!="?")-base}'
            if q=='B' and tape[pos+1]=='1' and 'B' in stopq:
                return f'{s} CfgL  l={"".join(tape[pad:pos+1]).lstrip("?")!r} r={"".join(tape[pos+2:]).rstrip("?")!r}'
        tr=T[(q,sym)]
        if tr is None: return 'HALT'
        tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
    return 'none'
ctx={
 'collisionD': lambda n,m: (CfgL(LW('001101'),D(n)), 'T3: CfgJ l (D(2+n) r)'),
 'collision':  lambda n,m: (CfgL(LW('001101'),''), 'T3: CfgJ l (1111 r)'),
 'collide':    lambda n,m: (CfgR('','10'+D(0)+D(0)), 'T3: CfgJ l (D2 10 r)'),
 'defect0':    lambda n,m: (CfgR('','10'+D(0)+'1'+'11'*m+'0'), 'T3: CfgJ l (1111 D(m) 1 r)'),
 'defect0D':   lambda n,m: (CfgR('','10'+D(0)+D(m)), 'T3: CfgJ l (D(2+m) 10 r)'),
 'finishP':    lambda n,m: (CfgL(LW(S(0),'01','10'*(1+n)),''), 'T3: CfgJ l (D(1+b) r)'),
}
tm=sys.argv[1]; stopq=sys.argv[2] if len(sys.argv)>2 else 'AB'
for k,f in ctx.items():
    print(k, f(0,0)[1])
    for n in range(4):
        c0,desc=f(n,n)
        print('   n=%d'%n,go(tm,c0,stopq))
