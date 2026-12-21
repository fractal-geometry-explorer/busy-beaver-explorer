exec(open('rules.py').read().split("rules={")[0])
import random,sys
ctx={
 'collisionD': lambda n,m: (CfgL(LW('001101'),D(n)), 'T3: CfgJ l (D(2+n) r)'),
 'collide':    lambda n,m: (CfgR('','10'+D(0)+D(0)), 'T3: CfgJ l (D2 10 r)'),
 'defect0D':   lambda n,m: (CfgR('','10'+D(0)+D(m)), 'T3: CfgJ l (D(2+m) 10 r)'),
 'finishP':    lambda n,m: (CfgL(LW(S(0),'01','10'*(1+n)),''), 'T3: CfgJ l (D(1+b) r)'),
}
def go(tmn,c0,maxs=5000):
    T=parse({'T3':T3,'T4':T4,'G1':G1,'G2':G2}[tmn])
    L,q,R,o=norm(c0); pad=40
    lp=''.join(random.choice('01') for _ in range(pad)); rp=''.join(random.choice('01') for _ in range(pad))
    tape=list(lp+L+R+rp); pos=len(lp+L)-o; lo=pos; hi=pos; seenE1=False
    for s in range(maxs):
        sym=int(tape[pos])
        if q=='E' and sym==1: seenE1=True
        if seenE1 and s>0:
            std = (q=='A' and ''.join(tape[pos:pos+4])=='0100') or (q=='B' and tape[pos+1]=='1') or (q=='C' and ''.join(tape[pos+1:pos+4])=='100')
            if std and ((q=='A' and pos+4>hi) or (q!='A' and pos+1>=hi) or True):
                # print region from lo-2 to hi+2 and where pad starts
                a=min(lo,len(lp)); b=max(hi+1,len(lp+L+R))
                left=''.join(tape[a:pos+(0 if q=='A' else 1)]); right=''.join(tape[pos+(0 if q=='A' else 1):b])
                return f"{s:4d} {q} {'>' if q=='A' else '<'} | {left} | {right}  (visited {lo-len(lp)}..{hi-len(lp)}, orig {len(L)}+{len(R)})"
        tr=T[(q,sym)]
        if tr is None: return 'HALT'
        tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]; lo=min(lo,pos); hi=max(hi,pos)
    return 'none'
tm=sys.argv[1]
for k,f in ctx.items():
    for n in range(4):
        c0,desc=f(n,n)
        print(k,n,desc,'\n   ',go(tm,c0))
