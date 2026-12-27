"""Hybrid macro simulator for 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---.
State at a sample point: g0 (first run of blocks 1000), toks = [[word, gap], ...] where words are maximal non-block
strings and the last token is the end '100' with gap 1. One sweep is computed by simulating the machine on a small
window (left context + tokens j..j+w with big gaps replaced by distinct caps), cached by signature.

usage: python3 hybrid.py DUMP    checks every sweep against a dump of the run (c/dump.c STEPS > DUMP); 10^10 steps:
       99,191 sweeps from step 5,477, no mismatch, 92 window types."""
import sys
T={('A',0):(1,1,'B'),('A',1):(0,1,'C'),('B',0):(1,-1,'C'),('B',1):(0,1,'D'),('C',0):(0,-1,'D'),('C',1):(0,-1,'C'),('D',0):(1,1,'E'),('D',1):(0,-1,'A'),('E',0):(0,-1,'E'),('E',1):(1,1,'F'),('F',0):(0,1,'A')}
SMALL=6
def cap(i): return 12+10*i
def run_sweep(s, maxn=10**6):
    tape={i:int(ch) for i,ch in enumerate(s)}; p=0; st='D'; n=0; ol=0; mx=0
    while True:
        r=tape.get(p,0)
        if (st,r) not in T: return None,'HALT',mx
        w,m,s2=T[(st,r)]; tape[p]=w
        if m>0: ol+=w; p+=1
        else: p-=1; ol-=tape.get(p,0)
        st=s2; n+=1
        if p>mx: mx=p
        if n>maxn: return None,'LONG',mx
        if st=='D' and tape.get(p,0)==1 and ol==0: break
    hi=max(k for k,v in tape.items() if v)
    return ''.join(str(tape.get(i,0)) for i in range(p,hi+1)),'ok',mx-p
def tokenize(s):
    out=[]; i=0; cur=''; run=0
    while i<len(s):
        if s.startswith('1000',i) or (s[i:] in ('1','10','100')  and False):
            if cur: out.append(['t',cur]); cur=''
            run+=1; i+=4
        else:
            if run: out.append(['c',run]); run=0
            cur+=s[i]; i+=1
    if run: out.append(['c',run])
    if cur: out.append(['t',cur])
    return out
def norm(s):  # string of the tape -> (g0, toks) ; trailing end '1001' appears as '100' + one block
    if not s.endswith('000'): s=s+'000'
    tk=tokenize(s); g0=0; toks=[]
    i=0
    if tk and tk[0][0]=='c': g0=tk[0][1]; i=1
    while i<len(tk):
        w=tk[i][1]; i+=1; g=0
        if i<len(tk) and tk[i][0]=='c': g=tk[i][1]; i+=1
        toks.append([w,g])
    return g0,toks
def fix(g0,toks):
    i=0
    while i<len(toks)-1:
        if toks[i][1]==0:
            w=toks[i][0]+toks[i+1][0]; g=toks[i+1][1]
            if '1000' in w: return 'SPLIT'
            toks[i:i+2]=[[w,g]]
        else: i+=1
    return g0,toks
CACHE={}
stats={'cache':0,'sim':0}
def sweep(g0,toks):
    j=0
    while toks[j][0]=='10011': j+=1
    for w in range(0,len(toks)-j):
        # window tokens j..j+w
        last=j+w
        if not (last==len(toks)-1 or toks[last][1]>=SMALL): continue
        ctx='^' if (j==0 and g0==0) else 'P'
        win=toks[j:last+1]
        sig=(ctx,tuple((t, g if g<SMALL else -1-i) for i,(t,g) in enumerate(win)))
        if sig in CACHE: res=CACHE[sig]; stats['cache']+=1
        else:
            stats['sim']+=1
            s='1000'*3 if ctx=='P' else ''
            pos_last=None
            for i,(t,g) in enumerate(win):
                s+=t
                if i==len(win)-1: pos_last=len(s)
                s+='1000'*(g if g<SMALL else cap(i))
            out,flag,mx=run_sweep(s)
            if flag!='ok': res=(flag,)
            elif mx>=pos_last+4*(cap(len(win)-1) if win[-1][1]>=SMALL else 0)-8 and last<len(toks)-1: res=('WIDER',)
            else: res=('ok',out)
            CACHE[sig]=res
        if res[0]=='WIDER': continue
        if res[0]!='ok': return res[0]
        out=res[1]
        og0,otoks=norm(out)
        if ctx=='P' and og0>=SMALL+3 and win[0][1]>=SMALL and abs(og0-3-cap(0))<=12:   # the first window gap joined the left run
            og0=og0-cap(0)+win[0][1]
        # left part
        new_front=None
        if otoks and otoks[0][0]=='1001' and og0==0 and ctx=='P':   # overflow: new wall at the left end
            r=otoks[0][1]; otoks=otoks[1:]
            front=[['1001', (g0 if j==0 else g0)+1 if j>0 else None]]
            if j==0:
                newg0=0; first_gap=g0+(r-3); pre=[['1001',first_gap]]
            else:
                pre=[['1001',g0+1]]
                for i in range(j):
                    gl=toks[i][1]+1 if i<j-1 else toks[i][1]+(r-3)
                    pre.append(['0',gl])
                newg0=0
            # tokens of the window follow
        else:
            r=og0
            if ctx=='^': newg0=r; pre=[]
            elif j==0: newg0=g0+(r-3); pre=[]
            else:
                newg0=g0+1; pre=[['10010',g] for _,g in toks[:j]]
                pre[-1][1]+= r-4
        # map window gaps
        mid=[]
        for t,g in otoks:
            if g>=SMALL:
                found=None
                for i,(tw,gw) in enumerate(win):
                    if gw>=SMALL and abs(g-cap(i))<=4: found=gw+(g-cap(i))
                if found is None:
                    for i in range(len(win)-1):
                        if win[i][1]>=SMALL and win[i+1][1]>=SMALL:
                            d=g-cap(i)-cap(i+1)
                            if abs(d)<=12: found=win[i][1]+win[i+1][1]+d
                        elif win[i+1][1]>=SMALL:
                            d=g-cap(i+1)
                            if 0<=d<=40: found=win[i+1][1]+d
                if found is None: return 'ALIGN'
                g=found
            mid.append([t,g])
        return fix(newg0, pre+mid+[list(x) for x in toks[last+1:]])
    return 'NOWIN'
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    rows=[]
    for line in open(sys.argv[1]):
        f=line.split(); st=int(f[1]); s=''
        for x in f[2:]: s+= '1000'*int(x[1:]) if x.startswith('c') else x
        if st>=5477: rows.append((st,norm(s)))
    bad=0
    for (st,a),(st2,b) in zip(rows,rows[1:]):
        r=sweep(*a)
        if r!=b:
            bad+=1
            if bad<=5: print('MISMATCH',st,a[0],a[1][:5],'\n  real',b[0],b[1][:5],'\n  model',r if isinstance(r,str) else (r[0],r[1][:5]))
    print('rows',len(rows),'bad',bad,stats,'signatures',len(CACHE))
