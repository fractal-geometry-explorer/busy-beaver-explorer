"""The left end of the tape on its own (../README.md, section "Left ends").

  python3 left_end.py follow SECONDS [STOCK]   the left end of the start tape of the second counter (g2/start.txt up to
                                               the block u^71), fed with carries; STOCK replaces its stock a^762
  python3 left_end.py check [STOCK] [EVERY]    compare the jumps with exact cell simulations from every EVERY-th string
  python3 left_end.py tips                     the five tips of the regular left end, cell by cell

Everything left of a long block u^n sees the rest of the tape only through the packets that arrive.  So the left end is
followed under a short live counter that sends packets.  Levels are jumped as in g2/levels.py, but only if a carry
passes and rebuilds every string between them (synth/passes.py).  Levels far from the left end are taken off the tape;
their state is a function of the number of packets they have sent to the left, and they are put back when needed.
Every carry that leaves the lowest level is simulated exactly (g2/bsim.py)."""
import sys,re,time,os
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'g2')); sys.path.insert(1,os.path.join(HERE,'synth'))
from trip import *
import glv
from passes import passes,feed,cells,DSETS
KEEP,HIGH,LOW=8,20,5
def split(tape):
    """the part left of the levels, and the levels (digit set, digit, block, string after it), lower ones of set S"""
    s=tape; levels=[]
    while True:
        last=None
        for m in glv.BIG.finditer(s):
            if int(m.group(1))>=4: last=m
        if last is None: break
        junk=s[last.end():]; s2=s[:last.start()]
        if (not passes(junk,levels[-1][0])) if levels else (not glv.okjunk(junk)): break
        hit=[(g,i,x) for g,S in enumerate(DSETS) if not levels or g==0 for i,x in enumerate(S) if s2.endswith(' '+x) or s2==x]
        if not hit: break
        g,i,x=hit[0]; levels.append((g,i,int(last.group(1)),junk)); s=s2[:-len(x)].rstrip(' ')
    return s,levels[::-1]
def put_back(levels,sent):
    """levels taken off the tape, at the moment after the lowest of them has sent its packet number `sent`"""
    out=[]
    for g,d,n,junk in levels:
        out.append((g,0,n+(2 if d<=1 else 1)+2*(sent-1),junk)); sent=(4-d)+4*(sent-1)
    return out
def short(t):
    big=[x for x in t.split() if '^' in x and int(x.split('^')[1])>=(9 if x[0] in 'aw' else 20)]
    return ' '.join(t.split()[:10])+' ... '+' '.join(x if len(x)<14 else x[:2]+'~1e%d'%(len(x)-3) for x in big)
def follow(left,seconds,say=print,trace=None):
    s=Sim(); load(s,parse(left+' a^4 u a^4 u^300 a 1^8'),[('1',1)],0,0)
    t0=time.time(); off=[]; jumps=0; last=None; digit=None; stuck=0
    while time.time()-t0<seconds:
        c=run_to_ckpt(s,maxmacro=2*10**6)
        if c is None:
            l,r=dump(s); stuck+=1
            say(('HALT ' if s.halted else 'no carry any more (the row collapses): ')+short(show(l))[:300]+' | '+show(r)[:100])
            if s.halted or stuck==2: return 'halt' if s.halted else 'collapse',jumps
            continue
        p,lv=split(c[0])
        if not lv or lv[-1][0]==0: continue
        d=lv[-1][1]; assert digit is None or d==(digit+1)%4
        if d==0 and off and digit==3: off[-1][1]+=1
        digit=d
        if trace is not None: trace.append(p)
        k=re.sub(r'\d+','',short(p))
        if k!=last or jumps%5000==0:
            say(f'{time.time()-t0:.0f} s, jump {jumps}, {len(lv)+sum(len(x[0]) for x in off)} levels: {short(p)[:300]}'); last=k
        if len(lv)<=LOW and d==0 and off and off[-1][1]>0:
            g,sent=off.pop(); lv=lv[:-1]+put_back(g,sent)
        elif len(lv)>=HIGH and d!=3:
            off.append([lv[KEEP:],0]); lv=lv[:KEEP]; lv.append((1,0,4*lv[-1][2]+5,' a 1^8'))
        digit=lv[-1][1]; c=glv.cmax(lv)
        if c:
            if off: off[-1][1]+=(digit+c)//4
            lv=glv.apply(p,lv,c); digit=3; jumps+=1
        else: lv=glv.join(p,lv)
        load(s,parse(lv),[('1',1)],0,0)
    return 'time',jumps
def start(stock=None):
    t=open(os.path.join(HERE,'g2','start.txt')).read(); t=t[:t.index(' u^71 ')]+' u^71'
    return t.replace('a^762',f'a^{stock}') if stock else t
def words(c):
    """cells to words, as g2/bsim.py prints them: greedy u, a, 1; three or more a u become w"""
    t=re.sub(r'101011|10|1',lambda m:{'101011':'u','10':'a','1':'1'}[m.group()],c); t=re.sub(r'(au){3,}',lambda m:'w'*(len(m.group())//2),t)
    return ' '.join(m.group()[0]+(f'^{len(m.group())}' if len(m.group())>1 else '') for m in re.finditer(r'u+|a+|1+|w+|0+',t))
def check(stock,every):
    """exact: from every EVERY-th string of the jump run, put one level at digit 3 right of it, feed 60 packets to the cells
    and look for the next strings of the jump run in the same order; counts the starts from which the next one is not seen"""
    tr=[]; follow(start(stock),4,say=lambda x:None,trace=tr); want=[p for i,p in enumerate(tr) if i==0 or tr[i-1]!=p]
    starts=found=0; bad=[]
    for i in range(0,len(want)-1,every):
        left=cells(want[i]+' a 1^6 a u 1^4 u^8'); starts+=1; j=i+1
        for _ in range(60):
            left=feed(left,10**7)
            if left is None: break
            while j<len(want) and left.startswith(cells(want[j])+'10'): j+=1
        found+=j-i-1
        if j==i+1: bad.append(i)
    print(f'{len(want)} strings, {starts} starts, {found} next strings found; starts without the next string: {bad}')
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='follow': print(*follow(start(a[2] if len(a)>2 else None),float(a[1])))
    if a[0]=='check': check(a[1] if len(a)>1 else '6',int(a[2]) if len(a)>2 else 5)
    if a[0]=='tips':
        Q=' a^4 u a 1^8 a 1^6 a 1^8'
        X=['1^9 a u a 1^6 a 1^6'+Q,'1^15 u a 1^6 a','1^15 u a 1^12','1^9 a u a 1^6 a 1^6 u 1^4 a 1^8','1^9 a u a 1^6 a 1^12 a 1^6 a 1^8']
        for i in range(5):
            print(X[i],feed(cells(X[i]))==cells(X[(i+1)%5]+(' u'+Q if i==0 else '')+' u'))
