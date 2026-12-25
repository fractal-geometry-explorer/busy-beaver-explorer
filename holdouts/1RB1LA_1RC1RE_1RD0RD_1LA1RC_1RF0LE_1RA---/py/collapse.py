"""What a collapse does to the row on its right (../README.md, section "What a collapse does").

  python3 collapse.py check               the rule of lean/Collapse.lean against cell runs, 200 random rows
  python3 collapse.py strings             which inert strings of the second counter the sweep passes, and which stop it
  python3 collapse.py tally SEED K STEPS  K random rows, the left end of the real tape, STEPS steps after the collapse
  python3 collapse.py ends SEED K STEPS WORDS   the same with K random used-up left ends of WORDS words
  python3 collapse.py over STRING LO HI K [SEED]   K random rows left of a string that stops the sweep (K or I5), last
                                          block LO to HI words: how the head comes over the string to the right
  python3 collapse.py one STRING N N ...  the same for rows of one block of N words
The last four run ../regular/life.c or exit.c (compiled into a temporary directory)."""
import os,random,re,subprocess,sys,tempfile
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from left_end import cells,words
T={(0,'0'):('1',1,1),(0,'1'):('1',-1,0),(1,'0'):('1',1,2),(1,'1'):('1',1,4),(2,'0'):('1',1,3),(2,'1'):('0',1,3),
   (3,'0'):('1',-1,0),(3,'1'):('1',1,2),(4,'0'):('1',1,5),(4,'1'):('0',-1,4),(5,'0'):('1',1,0)}
PK='1000111110'
REAL='1^3 a 1^12 u 1^4 a 1^8 a^4 u a 1^12 a 1^12 u'      # the left end of the real tape when its stock is used up
MARK='1111100000111110000011111110'[:-1]; TOP='1'*13+'0'+'1'*13
STRINGS={'S':'a 1^6 a u 1^4','T':'a^2 u 1^4 a^2 u 1^4','J':'a 1^6 a u a 1^8 u a 1^6 a 1^8 a^2 u 1^6',
  'K':'a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8 a^2 u 1^6','I5':'a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8',
  'I6':'a 1^6 a u a 1^8 u^2 a 1^6 a 1^8 u'}
def answer(left,lim=300000):
    """a packet arrives at `left`: the tape left of the head and the state when the head leaves again, or None"""
    t=list('0'*400+left+PK); i=400+len(left); q=4
    for _ in range(lim):
        if i>=len(t): return ''.join(t).lstrip('0'),'ABCDEF'[q]
        if i<0 or (q,t[i]) not in T: return None
        a=T[q,t[i]]; t[i]=a[0]; i+=a[1]; q=a[2]
    return None
def after(X,ns,n):
    """the tape after the collapse: X, blocks of ns words (left to right), top block of n words; head position, state"""
    return X+'1'+'0'*9+''.join(MARK+'0'*(6*k-7) for k in ns)+TOP+'0'*(6*n+7)+'1'*7, len(X), 4
def check():
    r=answer(cells(REAL)); assert r[1]=='E' and r[0].endswith('10111'); X=r[0][:-5]
    rng=random.Random(3); ok=0
    for _ in range(200):
        ns=[rng.randint(2,40) for _ in range(rng.randint(0,5))]; n=rng.randint(4,60)
        L=cells(REAL+' u'+''.join(f' a 1^6 a u 1^4 u^{k}' for k in ns)+f' a^2 u 1^4 a^2 u 1^4 u^{n} a 1^7')
        t=['0']*50+list(L)+['1','1']+['0']*400; i=50+len(L); q=0; want=after(X,ns,n)[0]
        for k in range(10**7):
            a=T[q,t[i]]; t[i]=a[0]; i+=a[1]; q=a[2]
            if q==4 and k>300 and i-t.index('1')==len(X) and ''.join(t).strip('0')==want: ok+=1; break
    print(f'{ok} of 200 rows give the tape of the rule')
def strings():
    for m in re.finditer(r"'(I\d+)':'([^']*)'",open(os.path.join(HERE,'../lean/zone_rules.py')).read()): STRINGS[m.group(1)]=m.group(2)
    start=open(os.path.join(HERE,'g2/start.txt')).read()
    for n,s in STRINGS.items():
        t=list('1'*48+cells('u '+s+' u^6')+PK); i=len(t)-10; q=4            # a packet passes the string first
        while not (q==4 and i<=48 and ''.join(t[i:i+10])==PK): a=T[q,t[i]]; t[i]=a[0]; i+=a[1]; q=a[2]
        Y=''.join(t[i+10:]); t=list('0'*60+'1'*60+'10111'+Y); i=125; q=4
        while 100<=i<len(t): a=T[q,t[i]]; t[i]=a[0]; i+=a[1]; q=a[2]
        print(n,'passed' if i==len(t) and q==4 and ''.join(t).endswith('0111') else 'the sweep turns here',
              f'(on the start tape of the second counter: {start.count(" "+s+" ")} times)')
def used_up(rng,n):
    """a random left end of n words, fed with packets until one leaves in state E right of 1 0 1 1 1"""
    c=''.join(rng.choice(['101011','10','111111','1','1111','101011','10']) for _ in range(n))
    for _ in range(60):
        r=answer(c)
        if r is None or r[1] not in 'DE': return None
        if r[1]=='E': return r[0][:-5] if r[0].endswith('10111') and len(r[0])>8 else None
        c=r[0]
def go(jobs,steps):
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['gcc','-O2','-o',d+'/life',os.path.join(HERE,'../regular/life.c')],check=True)
        out=subprocess.run([d+'/life',steps,'1'],input='\n'.join('%s %d %d'%after(*j) for j in jobs),capture_output=True,text=True).stdout.split('\n')
    halts=sorted(int(o.split()[1]) for o in out if o.startswith('HALT'))
    print(f'{len(jobs)} collapses, {len(set((X,tuple(ns),n) for X,ns,n in jobs))} different, {len(halts)} halts within {steps} steps, at',halts)
def row(rng):
    k=rng.randint(1,4); a=rng.randint(2,14); ns=[]
    for _ in range(k): ns.append(a); a=4*a+rng.randint(-3,8)
    return ns,a
def swept(s,nb=12):
    """what a packet leaves of string s and a block of nb words right of it"""
    t=list('1'*48+cells('u u '+s+f' u^{nb-2}')+PK); i=len(t)-10; q=4
    while not (q==4 and i<=54 and ''.join(t[i:i+10])==PK): a=T[q,t[i]]; t[i]=a[0]; i+=a[1]; q=a[2]
    return ''.join(t[i+10:])
def over(name,rows,steps='100000000000'):
    """from the moment the head is let out of the real left end: levels at digit 3, the string, a swept block"""
    X=answer(cells(REAL))[0]; E=swept(STRINGS[name]); inp=[]
    for ns in rows:
        Y=X+''.join('1'*14+'111110'*(k+1) for k in ns)+E; inp.append('%s %d 4 %d'%(Y+'1',len(X),len(Y)))
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['gcc','-O2','-o',d+'/exit',os.path.join(HERE,'../regular/exit.c')],check=True)
        out=subprocess.run([d+'/exit',steps],input='\n'.join(inp),capture_output=True,text=True).stdout.split('\n')
    C=Counter(); m=STRINGS[name]; B=cells(m[m.index('a 1^6 a 1^8 u^2'):]+' u^11')      # without its first 32 cells
    for ns,o in zip(rows,out):
        f,k,q,t=o.split(' ')
        C['halt' if f=='HALT' else 'not yet over' if f=='long' else 'back in D' if q=='D' and t.endswith(B)
          else 'second sweep' if q=='E' and t.endswith('10111') else 'other']+=1
        if len(rows)<9: print(ns,f,k,q,words(t)[:150])
    print(dict(C))
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='check': check()
    if a[0]=='strings': strings()
    if a[0] in ('tally','ends'):
        rng=random.Random(int(a[1])); K=int(a[2]); X=answer(cells(REAL))[0][:-5]; Xs=[X]*K
        if a[0]=='ends':
            Xs=set()
            while len(Xs)<K: Xs|={used_up(rng,int(a[4]))}-{None}
            Xs=sorted(Xs)
        go([(X,*row(rng)) for X in Xs],a[3])
    if a[0]=='one': over(a[1],[[int(n)] for n in a[2:]])
    if a[0]=='over':
        rng=random.Random(int(a[5]) if len(a)>5 else 1); R=[]
        for _ in range(int(a[4])):
            n=rng.randint(int(a[2]),int(a[3])); ns=[]
            while n>1 and len(ns)<rng.randint(1,6): ns.insert(0,n); n=(n+rng.randint(-8,3))//4
            R.append(ns)
        over(a[1],R)
