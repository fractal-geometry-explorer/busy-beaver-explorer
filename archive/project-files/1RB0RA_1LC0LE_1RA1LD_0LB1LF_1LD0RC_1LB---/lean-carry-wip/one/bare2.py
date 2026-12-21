import json,sys
sys.path.insert(0,'/root/w')
from sf import *
D=json.load(open('/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/data/tails.json'))
S=[''.join(t) for t in D['tails']]
def direct(word):
    c=Config.parse('X A> '+' '.join(word)+' 0^inf'); seen=[]
    def stop(c):
        if len(c.left)==1 and isinstance(c.left[0],Ctx) and not c.steps.is_zero():
            r=c.right; st=STATES[c.state]
            if (st=='C' and r and r[0]==1) or (st=='B' and len(r)>1 and r[1]==0 and r[0] in (0,1)):
                seen.append((st,''.join(str(x) for x in r if isinstance(x,int)))); return True
        return False
    run(M,c,stop,max_moves=200000,rotate=True)
    return seen[-1]
def after(st,r):
    # convert signal tape to finished word
    if st=='C': return r, 'C', None
    kind='Bv' if r[0]=='1' else 'Bz'
    i=2; n=0
    while r.startswith('100',i): n+=1; i+=3
    rest=r[i:]
    if kind=='Bv': return '110'*2+'11'+'100'*(n-1)+rest, kind, n
    return '110'*6+'11'+'100'*(n-5)+rest, kind, n
def levels(w):
    # parse into (a,b) levels; returns list and leftover
    L=[]; i=0
    while True:
        a=0
        while w.startswith('110',i): a+=1; i+=3
        if not w.startswith('11',i): return L, w[i-3*a:]
        i+=2; b=0
        while w.startswith('100',i): b+=1; i+=3
        L.append((a,b))
        if i>=len(w): return L,''
def big(a,b): return a+b-b%2>=8
def classify(w):
    # strip big levels; remaining must be a tail word (exact)
    for k in range(0,40):
        L,rest=levels(w)
        if w in S: return ('tail',S.index(w))
        if not L or not big(*L[0]): return ('new',w)
        # drop first level
        a,b=L[0]; w=w[3*a+2+3*b:]
    return ('?',w)
start=set()
for r in D['runs']:
    if not r['Fs'] : start.add(r['j'])
print('front-adjacent seeds', sorted(start))
todo=[S[j] for j in sorted(start)]; seen=set(); new=[]
while todo:
    w=todo.pop()
    if w in seen: continue
    seen.add(w)
    st,r=direct(w)
    aw,kind,n=after(st,r)
    if kind=='Bz' and n<6: print('WEAK Bz',n); 
    if kind=='Bv' and n<1: print('WEAK Bv',n)
    cl=classify(aw)
    tag = S.index(w) if w in S else 'NEW'
    print(tag, kind, n, '->', cl if cl[0]=='tail' else (cl[0], levels(cl[1])))
    if cl[0]=='new': 
        # if the after-front starts with a non-big level, it's a new bare word
        todo.append(cl[1]); new.append(cl[1])
    elif cl[0]=='tail':
        # front then tail directly if nothing big was stripped; record whether it is directly adjacent
        if aw==S[cl[1]]: todo.append(S[cl[1]])
print('new words', len(set(new)))
