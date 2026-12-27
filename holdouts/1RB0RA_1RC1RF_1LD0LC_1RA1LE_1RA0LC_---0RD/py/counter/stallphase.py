"""The stalled form: jump ahead entry by entry. A snapshot is taken each time the head steps into the last long block
(cell X0 -> X0+1). Left of X0: counter, flag, blocks, inner counters. Right: the last block in excursion form, a fixed
prefix, a ternary run in the right part, padding."""
import sys,os,re,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hybrid3 import HEAD,cval,comp,run,BIN
from verify2 import rundigits,OUT
from zonerec import urun
HD=re.compile(HEAD)
TOKV={'1001':'A','1000':'B','1011':'C'}
def decode(x):
    """x: tokens of a run then 1001 padding then '1'. returns hits i (>=1) or None"""
    toks=[x[i:i+4] for i in range(0,len(x)-len(x)%4,4)]
    L=[]
    for t in toks:
        if t not in TOKV: break
        L.append(TOKV[t])
    if not L: return None
    while len(L)>1 and L[-1]=='A': L.pop()
    r=0
    for d in reversed(L[1:]): r=3*r+'ABC'.index(d)
    for i in (3*r//2,3*r//2+1,3*r//2+2,(3*r+1)//2,(3*r+2)//2):
        if i>=1 and (2*i)//3==r and 'ACB'[i%3]==L[0]: return i
    return None
def x0_of(tape):
    t=tape.replace('^','')
    m=HD.match(t); runs=[z for z in re.finditer(r'(?:1101){12,}|(?:1001){12,}',t[m.end():])]
    return None
_ECACHE={}
def entries(tape,state,x0,E,maxsteps=20000000000):
    """the first E entries (one sample is shared by the jumps that look at the same tape)"""
    key=(tape,state,x0)
    if key in _ECACHE:
        R,end,E0,m0=_ECACHE[key]
        if E<=len(R): return R[:E],None
        if end is not None or m0>=maxsteps and E0>=E: return R,end
    R,end=_entries(tape,state,x0,E,maxsteps)
    _ECACHE.clear(); _ECACHE[key]=(R,end,E,maxsteps)
    return R,end
def _entries(tape,state,x0,E,maxsteps):
    out=run([BIN+'cross',tape,state,str(x0),str(E),str(maxsteps)])
    R=[]
    for l in out:
        p=l.split()
        if p[0]=='X': R.append((p[3].split('|')[0],p[3].split('|')[1],p[2]))
        else: return R,l
    return R,None
def split_left(left):
    m=HD.match(left)
    if not m: return None
    L,cnt,flag=m.groups()
    return L,len(cnt)//6,cval(cnt,flag),left[m.end():]
def head_of(L,k,C):
    digs=format(C>>1,'0%db'%k) if k else ''
    return L+''.join('110110' if d=='1' else '100110' for d in digs)+'111011101110'+('110' if C&1 else '100')
def analyse(R,Lp):
    """per entry: (L,k,C,rest,prefix,i,total tokens)"""
    A=[]
    for left,right,st in R:
        sl=split_left(left)
        if sl is None: return None
        i=decode(right[Lp:])
        if i is None: return None
        A.append(sl+(right[:Lp],i,(len(right)-Lp)//4,st,right[Lp+4*((len(right)-Lp)//4):]))
    return A
def find_lp(R,lo=0):
    for Lp in range(lo,len(R[-1][1])-40,2):
        A=analyse(R[-30:],Lp)
        if A and len(set(a[4] for a in A[::1]))<=27 and A[-1][5]>A[0][5] and all(urun(a[5])==R[-30+n][1][Lp:Lp+len(urun(a[5]))] for n,a in enumerate(A)) and re.fullmatch(r'(1001)*',R[-1][1][Lp+len(urun(A[-1][5])):Lp+4*A[-1][6]]): return Lp
    return None
def jump(tape,state,x0,log,E=120):
    """returns (tape,state,info). Advances through the stall to just before the binary counter overflows."""
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    blk=re.match(r'(01)?((?:1001)+)',R[-1][1])
    Lp=find_lp(R,blk.end() if blk else 0)
    if Lp is None: return None,None,'no run found in the right part'
    A=analyse(R[-112:],Lp)
    if A is None: return None,None,'entries do not decode'
    for P in (1,2,3,4,6,8,9,12,18,24,27,36):
        if 3*P+1>len(A): break
        a,b,c=A[-1],A[-1-P],A[-1-2*P]
        if a[:2]==b[:2]==c[:2] and a[3]==b[3]==c[3] and a[4]==b[4]==c[4] and a[7]==b[7] and a[2]-b[2]==b[2]-c[2]>0 and a[5]-b[5]==b[5]-c[5]:
            dC=a[2]-b[2]; di=a[5]-b[5]; L,k,C,rest,pre,i,ntok,st,tl=a
            cap=2**(k+1)-1
            m=(cap-C)//dC-2
            if m<=0: return R[-1][0]+'^'+R[-1][1],st,dict(note='near the overflow',k=k,L=L,left=cap-C,P=P,dC=dC,di=di,i=i)
            C2=C+m*dC; i2=i+m*di; u=urun(i2)
            if len(u)//4>ntok-3: return None,None,'the run has used up the right part (%d digits, %d copies)'%(len(u)//4,ntok)
            t2=head_of(L,k,C2)+rest+'^'+pre+u+'1001'*(ntok-len(u)//4)+tl
            return t2,st,dict(note='jumped',k=k,L=L,left=cap-C2,P=P,dC=dC,di=di,i=i2,digits=len(u)//4,entries=m*P)
    return None,None,'no period found'

# ---- the second stalled form: the run stands in the other alignment and is a plain base-3 number ----
TOK2={'0110':0,'0010':1,'1110':2}; UN2=['0110','0010','1110']
def split2(x):
    """right part = prefix + plain base-3 number in the tokens 0110/0010/1110 (low digit first) + tail of < 4 cells"""
    for tl in range(4):
        p=len(x)-tl; n=0
        while p>=4 and x[p-4:p] in TOK2: p-=4; n+=1
        if n>=12:
            v=0
            for q in range(len(x)-tl-4,p-4,-4): v=3*v+TOK2[x[q:q+4]]
            return x[:p],v,n,x[len(x)-tl:]
    return None
def num2(v,n):
    o=[]
    for _ in range(n): o.append(UN2[v%3]); v//=3
    assert v==0
    return ''.join(o)
def jump2(tape,state,x0,log,E=700):
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    A=[]
    for left,right,st in R[-600:]:
        sl=split_left(left); sp=split2(right)
        if sl is None or sp is None: return None,None,'not the second stalled form'
        A.append((sl,sp,st))
    for P in range(1,199):
        (sa,pa,ta),(sb,pb,tb),(sc,pc,tc)=A[-1],A[-1-P],A[-1-2*P]
        if ta==tb==tc and sa[:2]==sb[:2]==sc[:2] and sa[3]==sb[3]==sc[3] and pa[0]==pb[0]==pc[0] and pa[2:]==pb[2:]==pc[2:] \
           and sa[2]-sb[2]==sb[2]-sc[2]>0 and pa[1]-pb[1]==pb[1]-pc[1]>=0:
            dC=sa[2]-sb[2]; dN=pa[1]-pb[1]; L,k,C,rest=sa; pre,v,n,tl=pa
            cap=2**(k+1)-1; m=(cap-C)//dC-2
            if m<=0: return R[-1][0]+'^'+R[-1][1],ta,dict(note='near the overflow',k=k,L=L,P=P,dC=dC,di=dN,i=v,form=2)
            v2=v+m*dN
            if v2>=3**(n-3): return None,None,'the number has used up the right part'
            return head_of(L,k,C+m*dC)+rest+'^'+pre+num2(v2,n)+tl,ta,dict(note='jumped',k=k,L=L,P=P,dC=dC,di=dN,i=v2,form=2,entries=m*P)
    return None,None,'no period found (second form)'

# ---- a marker walking through the right part: right = P + 1001^a + M + 1001^b + T, a grows and b shrinks ----
def split3(x):
    runs=[m for m in re.finditer(r'(?:1001){4,}',x)]
    if len(runs)<2: return None
    r1,r2=runs[-2],runs[-1]
    return x[:r1.start()],(r1.end()-r1.start())//4,x[r1.end():r2.start()],(r2.end()-r2.start())//4,x[r2.end():]
def jump3(tape,state,x0,log,E=600):
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    A=[]
    for left,right,st in R[-500:]:
        sl=split_left(left); sp=split3(right)
        if sl is None or sp is None: return None,None,'not a walking marker'
        A.append((sl,sp,st))
    for P in range(1,160):
        (sa,pa,ta),(sb,pb,tb),(sc,pc,tc)=A[-1],A[-1-P],A[-1-2*P]
        if ta==tb==tc and sa[:2]==sb[:2]==sc[:2] and sa[3]==sb[3]==sc[3] and pa[0]==pb[0]==pc[0] and pa[2]==pb[2]==pc[2] and pa[4]==pb[4]==pc[4] \
           and sa[2]-sb[2]==sb[2]-sc[2]>0 and pa[1]-pb[1]==pb[1]-pc[1]==pb[3]-pa[3]==pc[3]-pb[3]>0:
            dC=sa[2]-sb[2]; da=pa[1]-pb[1]; L,k,C,rest=sa; pre,a,mid,b,tl=pa
            cap=2**(k+1)-1; m=min((cap-C)//dC-2,(b-6)//da)
            if m<=0: return None,None,'walking marker: too close to the end or to the overflow'
            return head_of(L,k,C+m*dC)+rest+'^'+pre+'1001'*(a+m*da)+mid+'1001'*(b-m*da)+tl,ta,dict(note='jumped',k=k,L=L,P=P,dC=dC,di=da,i=b-m*da,form=3,entries=m*P)
    return None,None,'no period found (walking marker)'

# ---- a base-3 number in the other alignment that grows to the right into a run of 1001 (padding) ----
def b3len(v):
    n=0
    while v: v//=3; n+=1
    return n
def split4(x):
    best=None
    for m in re.finditer(r'(?:1001){4,}',x):
        s0=m.start(); p=s0; D=[]
        while p>=4 and x[p-4:p] in TOK2: p-=4; D.append(TOK2[x[p:p+4]])
        if len(D)>=4 and (best is None or len(D)>len(best[1])): best=(p,D[::-1],m)
    if best is None: return None
    p,D,m=best; v=0
    for d in reversed(D): v=3*v+d
    return x[:p],v,len(D),(m.end()-m.start())//4,x[m.end():]
def jump4(tape,state,x0,log,E=700):
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    A=[]
    for left,right,st in R[-600:]:
        sl=split_left(left); sp=split4(right)
        if sl is None or sp is None: return None,None,'no growing number'
        A.append((sl,sp,st))
    if len(set(a[1][2]+a[1][3] for a in A))!=1 or len(set(a[1][2]-b3len(a[1][1]) for a in A))!=1: return None,None,'growing number: width not regular'
    tot=A[0][1][2]+A[0][1][3]; dl=A[0][1][2]-b3len(A[0][1][1])
    for P in range(1,199):
        (sa,pa,ta),(sb,pb,tb),(sc,pc,tc)=A[-1],A[-1-P],A[-1-2*P]
        if ta==tb==tc and sa[:2]==sb[:2]==sc[:2] and sa[3]==sb[3]==sc[3] and pa[0]==pb[0]==pc[0] and pa[4]==pb[4]==pc[4] \
           and sa[2]-sb[2]==sb[2]-sc[2]>0 and pa[1]-pb[1]==pb[1]-pc[1]>0:
            dC=sa[2]-sb[2]; dN=pa[1]-pb[1]; L,k,C,rest=sa; pre,v,n,pad,tl=pa
            cap=2**(k+1)-1; m=(cap-C)//dC-2
            if m<=0: return None,None,'growing number: too close to the overflow'
            # the number must keep at least 6 copies of padding
            room=3**(tot-6-dl)-1
            m=min(m,(room-v)//dN)
            if m<=0: return None,None,'growing number: padding used up'
            v2=v+m*dN; n2=b3len(v2)+dl
            o=[]
            vv=v2
            for _ in range(n2): o.append(UN2[vv%3]); vv//=3
            return head_of(L,k,C+m*dC)+rest+'^'+pre+''.join(o)+'1001'*(tot-n2)+tl,ta,dict(note='jumped',k=k,L=L,P=P,dC=dC,di=dN,i=v2,form=4,entries=m*P,limited=(m==(room-v)//dN))
    return None,None,'no period found (growing number)'

# ---- general: over a period only one window changes, and it is a plain base-3 number (tokens 0110/0010/1110) at
# some offset; its high zeros may look like padding. Read it, extrapolate it linearly, write it back. ----
def tok2_run(x,lo,hi,o,T=TOK2):
    """maximal run of tokens of T at positions = o mod 4 that covers [lo,hi); (start,end) or None"""
    s=lo-((lo-o)%4)
    if s<0: return None
    e=s
    while e<hi:
        if x[e:e+4] not in T: return None
        e+=4
    while s>=4 and x[s-4:s] in T: s-=4
    while x[e:e+4] in T: e+=4
    return s,e
def val1(x,s,e):
    """hits held by a run (run law, tokens 1001/1000/1011) in x[s:e]"""
    return decode(x[s:e]+'1')
def val2(x,s,e):
    v=0
    for q in range(e-4,s-4,-4): v=3*v+TOK2[x[q:q+4]]
    return v
def jump5(tape,state,x0,log,E=700):
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    A=[(split_left(l),r,s) for l,r,s in R[-600:]]
    if any(a[0] is None for a in A): return None,None,'left part not a counter'
    for P in range(1,199):
        (sa,ra,ta),(sb,rb,tb),(sc,rc,tc)=A[-1],A[-1-P],A[-1-2*P]
        if not (ta==tb==tc and sa[:2]==sb[:2]==sc[:2] and sa[3]==sb[3]==sc[3] and sa[2]-sb[2]==sb[2]-sc[2]>0 and len(ra)==len(rb)==len(rc)): continue
        d=[i for i in range(len(ra)) if not ra[i]==rb[i]==rc[i]]
        if not d: continue
        lo,hi=d[0],d[-1]+1
        for enc,o in [(a,b) for a in ('plain','run') for b in range(4)]:
            T,val=(TOK2,val2) if enc=='plain' else (TOKV,val1)
            w=_window((ra,rb,rc),lo,hi,o,T,'0110' if enc=='plain' else '1001')
            if w is None: continue
            s,e=w
            if not (ra[:s]==rb[:s]==rc[:s] and ra[e:]==rb[e:]==rc[e:]): continue
            va,vb,vc=(val(x,s,e) for x in (ra,rb,rc))
            if None in (va,vb,vc) or not va-vb==vb-vc>0: continue
            # the same window and step must hold over the whole sample, period by period
            ok=True
            for q in range(3,max(4,min(len(A)//P,100//P+1))):     # the last 100 entries, period by period
                xq=A[-1-q*P][1]
                if len(xq)!=len(ra) or xq[:s]!=ra[:s] or xq[e:]!=ra[e:] or not all(xq[q_:q_+4] in T for q_ in range(s,e,4)) or val(xq,s,e)!=va-q*(va-vb) or A[-1-q*P][0][2]!=sa[2]-q*(sa[2]-sb[2]): ok=False; break
            if not ok: continue
            dC=sa[2]-sb[2]; dN=va-vb; L,k,C,rest=sa; nd=(e-s)//4
            cap=2**(k+1)-1; m=(cap-C)//dC-2
            if enc=='plain': lim=(3**nd-1-va)//dN-2     # stop two periods before the number carries out of its window
            else:                                         # the run must keep its top token empty
                lo_,hi_=0,(3**nd)//dN
                while lo_<hi_:
                    mid=(lo_+hi_+1)//2
                    if len(urun(va+mid*dN))//4<=nd-1: lo_=mid
                    else: hi_=mid-1
                lim=lo_-2
            if m<=0: return None,None,'number: too close to the overflow'
            m=max(0,min(m,lim))                # m = 0: already at the edge of its window (a wrap may follow)
            v2=va+m*dN
            if enc=='plain':
                o_=[]
                for _ in range(nd): o_.append(UN2[v2%3]); v2//=3
                body=''.join(o_)
            else: u=urun(v2); body=u+'1001'*(nd-len(u)//4)
            return head_of(L,k,C+m*dC)+rest+'^'+ra[:s]+body+ra[e:],ta,dict(note='jumped',k=k,L=L,P=P,dC=dC,di=dN,i=va+m*dN,form=5,entries=m*P,limited=(m!=(cap-C)//dC-2),enc=enc,win=(s,e,o))
    return None,None,'no period found (general)'

def _window(xs,lo,hi,o,T,zero):
    """the token run at offset o that covers [lo,hi) in every x of xs, cut above after the first run of three or more zero digits beyond
    the part that changes (what lies further up is other structure)"""
    w=[tok2_run(x,lo,hi,o,T) for x in xs]
    if None in w or len(set(w))!=1: return None
    s,e=w[0]
    # the number's own digits, then its padding (a run of zero digits), then other structure: cut after the padding
    q=hi+((o-hi)%4)
    while q<e:
        if all(x[q:q+4]==zero for x in xs):
            r=q
            while r<e and all(x[r:r+4]==zero for x in xs): r+=4
            if (r-q)//4>=3: return s,r
            q=r
        else: q+=4
    # no padding: keep only the changing part and the zero digits right above it
    top=hi+((o-hi)%4)
    while top<e and all(x[top:top+4]==zero for x in xs): top+=4
    return s,top

# ---- two levels: the number of jump5 wraps around its window and each wrap adds 1 to a second number just above
# (one token between them). Watch one wrap by plain simulation, check it, then jump with both as one number. ----
def jump6(tape,state,x0,log):
    t2,s2,info=jump5(tape,state,x0,log)
    if t2 is None or not info.get('limited') or info.get('enc')!='plain': return None,None,'no wrapping number'
    P,dC,dN,(s,e,o)=info['P'],info['dC'],info['di'],info['win']
    l0,r0=t2.split('^')
    w0=tok2_run(r0,s,s+4,o)                # the whole digit run, not only the part that changed in the sample
    if w0 is None: return None,None,'no wrapping number'
    s,e=w0; nd=(e-s)//4
    def parts(r):
        if r[e:e+4] in TOK2 or not all(r[q:q+4] in TOK2 for q in range(s,e,4)): return None
        w=tok2_run(r,e+4,e+8,o) if r[e+4:e+8] in TOK2 else None
        if w is None or w[0]!=e+4: return None
        return val2(r,s,e),val2(r,*w),w
    p0=parts(r0)
    if p0 is None: return None,None,'no second number above the window'
    n=6*P+P*(-(-60//P))
    R,end=entries(t2,s2,x0,n)
    if len(R)<n: return None,None,'wrap not reached: '+str(end)[:60]
    l1,r1,s1=R[-1]; p1=parts(r1); sl0,sl1=split_left(l0),split_left(l1)
    if p1 is None or sl1 is None or sl1[:2]!=sl0[:2] or sl1[3]!=sl0[3] or s1!=s2: return None,None,'the wrap changed the form'
    V0=p0[0]+3**nd*p0[1]; V1=p1[0]+3**nd*p1[1]
    if p1[1]!=p0[1]+1 or (sl1[2]-sl0[2])*dN!=dC*(V1-V0) or r1[:s]!=r0[:s] or r1[p1[2][1]:]!=r0[p1[2][1]:] or p1[2]!=p0[2]: return None,None,'the wrap does not carry into the number above'
    # jump with V = low + 3^nd * high, keeping three top digits of the high number zero
    hs,he=p1[2]; hd=(he-hs)//4
    L,k,C,rest=sl1; cap=2**(k+1)-1
    m=min((cap-C)//dC-2,(3**nd*3**(hd-3)-1-V1)//dN)
    if m<=0: return None,None,'two levels: too close to the overflow or to the end'
    V2=V1+m*dN; lo,hi=V2%3**nd,V2//3**nd
    def w(v,nn):
        o_=[]
        for _ in range(nn): o_.append(UN2[v%3]); v//=3
        return ''.join(o_)
    t3=head_of(L,k,C+m*dC)+rest+'^'+r1[:s]+w(lo,nd)+r1[e:e+4]+w(hi,hd)+r1[he:]
    return t3,s1,dict(note='jumped',k=k,L=L,P=P,dC=dC,di=dN,i=V2,form=6,entries=n+m*P)

# ---- two levels seen directly: the low number is short and wraps several times inside one sample, so jump5 finds no
# window. Read V = low + 3^nl * high (separator token 1100 between them) and check it grows linearly with the count. ----
def jump7(tape,state,x0,log,E=700):
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    A=[(split_left(l),r,s) for l,r,s in R[-600:]]
    if any(a[0] is None for a in A): return None,None,'left part not a counter'
    for P in range(1,199):
        (sa,ra,ta),(sb,rb,tb),(sc,rc,tc)=A[-1],A[-1-P],A[-1-2*P]
        if not (ta==tb==tc and sa[:2]==sb[:2]==sc[:2] and sa[3]==sb[3]==sc[3] and sa[2]-sb[2]==sb[2]-sc[2]>0 and len(ra)==len(rb)==len(rc)): continue
        d=[i for i in range(len(ra)) if not ra[i]==rb[i]==rc[i]]
        if not d: continue
        lo=d[0]
        for o in range(4):
            lw=[tok2_run(x,lo,lo+1,o) for x in (ra,rb,rc)]
            if None in lw or len(set(lw))!=1: continue
            s,e1=lw[0]; nl=(e1-s)//4
            if not all(x[e1:e1+4]=='1100' for x in (ra,rb,rc)): continue
            hw=_window((ra,rb,rc),e1+4,max(d[-1]+1,e1+5),o,TOK2,'0110')
            if hw is None or hw[0]!=e1+4: continue
            e2=hw[1]; nh=(e2-e1-4)//4
            if nh<4: continue
            def V(x):
                if not (all(x[q:q+4] in TOK2 for q in range(s,e1,4)) and x[e1:e1+4]=='1100' and all(x[q:q+4] in TOK2 for q in range(e1+4,e2,4))): return None
                return val2(x,s,e1)+3**nl*val2(x,e1+4,e2)
            va,vb,vc=V(ra),V(rb),V(rc)
            if None in (va,vb,vc) or not va-vb==vb-vc>0: continue
            ok=all(len(A[-1-q*P][1])==len(ra) and A[-1-q*P][1][:s]==ra[:s] and A[-1-q*P][1][e2:]==ra[e2:] and V(A[-1-q*P][1])==va-q*(va-vb)
                   and A[-1-q*P][0][2]==sa[2]-q*(sa[2]-sb[2]) and A[-1-q*P][0][:2]==sa[:2] and A[-1-q*P][2]==ta for q in range(3,len(A)//P))
            if not ok: continue
            dC=sa[2]-sb[2]; dN=va-vb; L,k,C,rest=sa; cap=2**(k+1)-1
            m=min((cap-C)//dC-2,(3**(nl+nh-3)-1-va)//dN)        # three top digits of the high number stay zero
            if m<=0: return None,None,'two levels (direct): too close to the overflow or to the end'
            V2=va+m*dN; lo_,hi_=V2%3**nl,V2//3**nl
            def w(v,nn):
                o_=[]
                for _ in range(nn): o_.append(UN2[v%3]); v//=3
                return ''.join(o_)
            return head_of(L,k,C+m*dC)+rest+'^'+ra[:s]+w(lo_,nl)+'1100'+w(hi_,nh)+ra[e2:],ta,dict(note='jumped',k=k,L=L,P=P,dC=dC,di=dN,i=V2,form=7,entries=m*P,limited=(m!=(cap-C)//dC-2))
    return None,None,'no period found (two levels, direct)'
