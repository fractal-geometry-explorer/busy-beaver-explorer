import sys,random,subprocess,pickle,os
sys.path.insert(0,'/tmp/w')
from tm1lib import left_cells,groups
from collections import defaultdict,Counter
M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
K=int(sys.argv[1]); ROUNDS=int(sys.argv[2]); BATCH=int(sys.argv[3]); WCAP=int(sys.argv[4]); seed=int(sys.argv[5])
random.seed(seed)
def toks_of_groups(gs):
    out=[]; i=0
    while i<len(gs):
        if gs[i]==(2,2):
            j=i
            while j<len(gs) and gs[j]==(2,2): j+=1
            out.append('W%d'%min(j-i,WCAP)); i=j
        else: out.append('%d.%d'%gs[i]); i+=1
    return out
def conc(toks):
    s=''
    for t in toks:
        if t[0]=='W':
            n=int(t[1:]); n= n if n<WCAP else random.randint(WCAP,WCAP+3)
            s+='01010101'*0+'0101'+'1111' if False else ''
            s+=('01'*2+'11'*2)*n
        else:
            p,q=map(int,t.split('.')); s+='01'*p+'11'*q
    return s.lstrip('0')
def grams(toks):
    w=['^']*(K-1)+toks+['$']
    return {tuple(w[i:i+K]) for i in range(len(w)-K+1)}
S=set()
src=sys.argv[6] if len(sys.argv)>6 else 'm1_tok_lines.pkl'
S=pickle.load(open(f"/mnt/project-files/lead36-converting-regions/S_K{K}_W{WCAP}.pkl","rb")) if os.path.exists(f"/mnt/project-files/lead36-converting-regions/S_K{K}_W{WCAP}.pkl") else set()
for n,l in enumerate([]):
    if n%int(os.environ.get('EV','7')): continue
    if not l[:1].isdigit(): continue
    S|=grams(toks_of_groups(groups(left_cells(l))))
print('init from first line only', len(S))
def build():
    nxt=defaultdict(list)
    for g in S: nxt[g[:-1]].append(g[-1])
    return nxt
def sample(nxt,maxlen):
    ctx=('^',)*(K-1); out=[]
    while True:
        opts=nxt.get(ctx)
        if not opts: return None
        t=random.choice(opts)
        if t=='$':
            return out if out else None
        out.append(t); ctx=(ctx+(t,))[1:]
        if len(out)>maxlen: return None
halts=[]
for r in range(ROUNDS):
    nxt=build(); words=[]
    tries=0
    while len(words)<BATCH and tries<BATCH*50:
        tries+=1
        w=sample(nxt,random.randint(3,40))
        if w: words.append(w)
    inp='\n'.join(conc(w) or '0' for w in words)+'\n'
    res=subprocess.run(['./passrun',M,'20000000'],input=inp,capture_output=True,text=True).stdout.split('\n')
    new=0; st=Counter()
    for w,x in zip(words,res):
        p=x.split(); st[p[0]]+=1
        if p[0]=='HALT': halts.append(w); continue
        if p[0]!='OK': continue
        g2=grams(toks_of_groups(groups(p[3] if p[3]!='-' else '')))
        d=g2-S
        if d: new+=len(d); S|=d
    print(r,len(S),'new',new,dict(st),flush=True)
    pickle.dump(S,open(f'/mnt/project-files/lead36-converting-regions/S_K{K}_W{WCAP}.pkl','wb'))
    if halts: print('HALT from',' '.join(halts[0])); break
pickle.dump(S,open(f'S_K{K}_W{WCAP}.pkl','wb'))
toks=Counter(t for g in S for t in g); print(sorted(toks))
