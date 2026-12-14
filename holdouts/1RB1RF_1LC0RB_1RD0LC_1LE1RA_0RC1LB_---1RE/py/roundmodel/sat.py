# k-gram saturation of the round model. tokens: letters + fragments; last token is an end word.
import sys,pickle
from model import sym,symend,tok,LET
k=int(sys.argv[1])
words=pickle.load(open('words600.pkl','rb'))
ENDS=set()
def grams(seq):
  s=['^']*(k-1)+list(seq)
  return {tuple(s[i:i+k]) for i in range(len(s)-k+1)}
G=set(grams(words[0]))
for w in words[:int(sys.argv[2])]: G|=grams(w)
isend=lambda t: t.startswith('$')
# mark end tokens with '$' prefix
def mark(seq): return list(seq[:-1])+['$'+seq[-1]]
G=set()
for w in words[:max(1,int(sys.argv[2]))]: G|=grams(mark(w))
start=tuple(['^']*(k-1))
OPS={start:{'P'}}
lawcache={}
def getlaw(op,ts):
  key=(op,tuple(ts))
  if key in lawcache: return lawcache[key]
  head='110' if op=='P' else ''
  cells=head+''.join(t.lstrip('$') for t in ts)
  if isend(ts[-1]):
    r=symend(cells)
    if r[0]=='halt': res=('halt',)
    elif r[0]=='loop' or r[1]!='C': res=('bad',r)
    else: res=('end',mark(tok(r[0])) if r[0] else ['$'])
  else:
    r=sym(cells)
    if r[0]=='enter': res=None
    elif r[0]=='halt': res=('halt',)
    elif r[0]=='loop' or r[1]!='C': res=('bad',r)
    else: res=('ok',tok(r[0]),r[2])
  lawcache[key]=res; return res
def nexts(ctx):
  return [g[-1] for g in G if g[:-1]==ctx]
changed=True; it=0
while changed:
  changed=False; it+=1
  for ctx in list(OPS):
    for op in list(OPS[ctx]):
      stack=[[]]
      while stack:
        ts=stack.pop()
        c=tuple((list(ctx)+ts)[-(k-1):]) if k>1 else ()
        for t in nexts(c):
          w=ts+[t]
          L=getlaw(op,w)
          if L is None:
            if len(w)>8: print('deep',op,ctx,w); sys.exit()
            stack.append(w); continue
          if L[0]=='halt': print('HALT reachable:',op,ctx,w); sys.exit()
          if L[0]=='bad': print('BAD',op,ctx,w,L); sys.exit()
          out=L[1]
          seq=list(ctx)+out
          if L[0]=='end':
            ng=grams_ctx=set()
            s=seq
            for i in range(len(s)-k+1): ng.add(tuple(s[i:i+k]))
            new=ng-G
            if new: G|=new; changed=True
            continue
          ops=L[2]
          # join with continuations of the input after w
          sctx=tuple((list(ctx)+w)[-(k-1):])
          conts=[[]]
          for _ in range(k-1):
            nc=[]
            for cc in conts:
              if cc and isend(cc[-1]): nc.append(cc); continue
              cx=tuple((list(sctx)+cc)[-(k-1):])
              for t2 in nexts(cx): nc.append(cc+[t2])
            conts=nc
          for cc in conts:
            s=seq+cc
            for i in range(len(s)-k+1):
              g=tuple(s[i:i+k])
              if g not in G: G.add(g); changed=True
          tctx=tuple(seq[-(k-1):])
          for o in ops:
            if o not in OPS.setdefault(tctx,set()): OPS[tctx].add(o); changed=True
  print('iter',it,'grams',len(G),'ctx',len(OPS),flush=True)
toks=sorted({t for g in G for t in g})
print('tokens',toks)
print('SATURATED: no halt reachable in the k-gram over-approximation')
pickle.dump((G,OPS),open(f'sat{k}.pkl','wb'))
