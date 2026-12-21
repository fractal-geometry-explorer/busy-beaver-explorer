import sys,random,collections,os
P=int(os.environ.get('P','1'))
from sim import T as TT
def toks_of_line(line):
    return line.split(':')[1].split()
def isblock(t): return t[0]!='.'
def cap(t,T):
    if t[0]!='.':
        n=int(t)
        return 'b%d'%n if n<T else 'b%dm%d'%(T,n%P)
    return 's'+t[1:]
WALLS={'.00','.01','.000','.001','.011','.0000','.0001','.00000'}
def word(toks,T):
    out=['^']; fz=False
    for i,t in enumerate(toks):
        c=cap(t,T)
        if i>0 and not fz and t[0]=='.' and (t in WALLS or (len(t)>2)):
            out.append(c+'W'); fz=True
        else: out.append(c+('f' if fz else ''))
    return out+['$']
def grams(w,k): return {tuple(w[i:i+k]) for i in range(len(w)-k+1)}
def tokenize(cells):
    e=len(cells)-1
    while e>0 and cells[e]==0: e-=1
    out=[];i=0
    while i<=e:
        j=i
        while j+1<=e+1 and j+1<len(cells) and cells[j]==1 and cells[j+1]==0: j+=2
        if j>i: out.append(str((j-i)//2)); i=j
        else:
            s=''
            while i<=e and not (i+1<len(cells) and cells[i]==1 and cells[i+1]==0): s+=str(cells[i]); i+=1
            out.append('.'+s)
    return out
def bounce(toks,maxsteps=10**6):
    cells=[]
    for t in toks:
        if t[0]!='.': cells+= [1,0]*int(t)
        else: cells+=[int(c) for c in t[1:]]
    off=50; tape=[0]*off+cells+[0]*(len(cells)+50)
    h=off;s=2;lo=h
    for st in range(maxsteps):
        if h>=len(tape)-2: tape+= [0]*100
        r=tape[h]; t=TT[(s,r)]
        if t is None: return 'HALT'
        w,d,s2=t; tape[h]=w; h+=d; s=s2
        if h<lo:
            lo=h
            if s==2: return tokenize(tape[lo:])
            if h<=1: return 'LEFT'
    return 'LIMIT'
if __name__=='__main__':
    fn,k,T,ntest,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
    random.seed(seed)
    G=set(); lines=open(fn).read().split('\n')
    for ln in lines[50:]:
        if ':' in ln: G|=grams(word(toks_of_line(ln),T),k)
    print('grams',len(G))
    succ=collections.defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1])
    starts=[g for g in G if g[0]=='^']
    viol=collections.Counter(); halts=0; ex={}
    for t in range(ntest):
        w=list(random.choice(starts))
        while w[-1]!='$' and len(w)<60:
            nx=succ.get(tuple(w[-(k-1):]))
            if not nx: break
            w.append(random.choice(nx))
        if w[-1]!='$': continue
        toks=[]
        for x in w[1:-1]:
            if x[0]=='b':
                n=int(x[1:]); 
                if n==T: n=T+random.choice([0,0,1,2,3,5,9])
                toks.append(str(n))
            else: toks.append('.'+x[1:])
        r=bounce(toks)
        if r=='HALT': halts+=1; ex.setdefault('HALT',[]).append(' '.join(toks)); continue
        if isinstance(r,str): viol[r]+=1; continue
        bad=grams(word(r,T),k)-G
        for b in bad:
            viol[b]+=1; ex.setdefault(b,(' '.join(toks),' '.join(r)))
    print('halts',halts)
    for e in ex.get('HALT',[])[:5]: print('  H',e)
    for b,v in viol.most_common(15): print(v,b, ex.get(b))
