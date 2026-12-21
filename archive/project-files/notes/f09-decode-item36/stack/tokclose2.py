# Exact closure check of a token-grammar language of trip-start words under stack.pass_map.
import sys, json
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/py'); import stack
cfg=json.load(open(sys.argv[1])); VMAX=9; G=cfg.get('gap',2)
TOK={}  # name -> (string, cls)
for s in cfg['X']: TOK['X'+s]=(s,'X')
for s in cfg['Y']: TOK['Y'+s]=(s,'Y')
for s in cfg['F']: TOK['F'+s]=(s,'F')
for s in cfg.get('H',[]): TOK['H'+s]=(s,'H')
BAN=set(tuple(b) for b in cfg['ban'])          # banned (prevcls, nextcls) adjacencies
ENDOK=set(cfg['end'])                            # classes allowed as last token
CS=cfg['c']
def ok(p,n):
    if n=='H': return p=='S'
    return (p,n) not in BAN
def nfa_step(states,x):
    out=set()
    for st in states:
        if st[0]=='c':
            if x in CS: out.add(('b','S',G))
        elif st[0]=='b':
            p=st[1]; g=st[2]
            if x=='$':
                if p in ENDOK: out.add(('acc',))
                continue
            for name,(s,cl) in TOK.items():
                if ok(p,cl) and s[0]==str(x) and (cl!='F' or g>=G):
                    g2=0 if cl=='F' else min(G,g+1)
                    out.add(('b',cl,g2) if len(s)==1 else ('t',name,1,g2))
        elif st[0]=='t':
            name,pos,g2=st[1],st[2],st[3]; s,cl=TOK[name]
            if x!='$' and s[pos]==str(x):
                out.add(('b',cl,g2) if pos+1==len(s) else ('t',name,pos+1,g2))
    return frozenset(out)
SYMS=list(range(10))+['$']
fl_block=stack.fl_block
def tstep(ts,x):
    """transducer: returns (ts2, emitted list, end?, fail-string)"""
    phase,ap,p=ts
    def flush(a,p):
        if a==1: return p+3,[]
        b=fl_block(a); b[0]+=p; return 2,b
    if phase=='c': return ('pair',x,0),[],False,None
    if phase=='copy': return ('copy',None,0),([] if x=='$' else [x]),x=='$',None
    if phase=='pair':
        if x==1: return ('u',ap,p),[],False,None
        if x=='$': p2,b=flush(ap+1,p); return ('copy',None,0),b+[1+p2],True,None
        if x>=2: p2,b=flush(ap,p); return ('copy',None,0),b+[1+p2,x-2],False,None
        return ('z1',ap,p),[],False,None
    if phase=='u':
        if x=='$':
            p2,b=flush(ap,p); p3,b2=flush(2,p2); return ('copy',None,0),b+b2+[1+p3],True,None
        p2,b=flush(ap,p); return ('pair',x+1,p2),b,False,None
    if phase=='z1':
        if x=='$': p2,b=flush(ap+1,p); return ('copy',None,0),b+[1+p2],True,None
        if x>=1: b=fl_block(ap+3); b[0]+=p; return ('copy',None,0),b+[x],False,None
        return ('z2',ap,p),[],False,None
    if phase=='z2':
        if x=='$': p2,b=flush(ap+1,p); return ('copy',None,0),b+[1+p2],True,None
        if x==0: p2,b=flush(ap+1,p); return ('copy',None,0),b+[1+p2],False,None
        return None,None,None,'HALT'
def out_feed(o,syms):
    # o = (subset, pendingzeros)
    S,z=o
    for x in syms:
        if x==0: z+=1; continue
        if x>VMAX: return None,'big'
        for _ in range(z):
            S=nfa_step(S,0)
        z=0
        S=nfa_step(S,x)
        if not S: return None,'reject'
    return (S,z),None
def out_end(o):
    S,z=o; S=nfa_step(S,'$'); return ('acc',) in S
start=(frozenset([('c',)]),('c',None,0),(frozenset([('c',)]),0))
seen={start:None}; todo=[start]; fails=[]
while todo and len(fails)<int(cfg.get('maxfail',5)):
    st=todo.pop(); I,ts,o=st
    for x in SYMS:
        I2=nfa_step(I,x)
        if not I2: continue
        ts2,em,end,f=tstep(ts,x)
        if f: fails.append(('HALT',st,x)); continue
        if ts2[0]!='copy' and ts2[2]>VMAX: fails.append(('bigp',st,x)); continue
        o2,why=out_feed(o,em)
        if o2 is None: fails.append((why,st,x)); continue
        if end:
            if ('acc',) not in I2: continue
            if not out_end(o2): fails.append(('reject-end',st,x))
            continue
        nst=(I2,ts2,o2)
        if nst not in seen: seen[nst]=(st,x); todo.append(nst)
print('states',len(seen),'fails',len(fails))
# reconstruct counterexample input prefixes
def path(st):
    w=[]
    while seen[st] is not None:
        st,x=seen[st]; w.append(x)
    return list(reversed(w))
for why,st,x in fails:
    w=path(st)+[x]
    print(why,'input prefix:',''.join(map(str,w)))
from collections import deque
def complete(I):
    q=deque([(I,[])]); vis={I}
    while q:
        S,w=q.popleft()
        if ('acc',) in nfa_step(S,'$'): return w
        for x in range(10):
            S2=nfa_step(S,x)
            if S2 and S2 not in vis: vis.add(S2); q.append((S2,w+[x]))
def accepts(word):
    S=frozenset([('c',)])
    for x in word:
        S=nfa_step(S,x)
        if not S: return False
    return ('acc',) in nfa_step(S,'$')
print('--- completed counterexamples')
for why,st,x in fails:
    w=path(st)+[x]
    if x=='$': w=w[:-1]; comp=[]
    else:
        S=frozenset([('c',)])
        for y in w: S=nfa_step(S,y)
        comp=complete(S)
        if comp is None: print('no completion',w); continue
    word=w+comp
    r=stack.pass_map(word[0],word[1:])
    if isinstance(r,str): print(why,''.join(map(str,word)),'->',r); continue
    out=[r[0]]+r[1]
    # longest accepted prefix of output
    S=frozenset([('c',)]); k=0
    for i,y in enumerate(out):
        S=nfa_step(S,y)
        if not S: break
        k=i+1
    print(why,'in',''.join(map(str,word)),'out',''.join(map(str,out)),'| ok up to',k, 'bad at', ''.join(map(str,out[max(0,k-6):k+4])))
