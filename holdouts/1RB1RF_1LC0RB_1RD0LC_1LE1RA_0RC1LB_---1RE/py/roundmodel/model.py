# Letter-level model of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE.
# Round: K-word w = 1110 Z ; next Z' = P(Z), P(Z) = one A-call on 110 Z.  V(Z) = one A-call on Z.
import sys
sys.setrecursionlimit(100000)
from round import T
GEAR={'1110':('D',),'01110':('o',),'000':('b',0),'010':('b',1)}
BIT={0:'000',1:'010'}
LET=['01110','1110','000','010']
def tok(s):
  out=[];i=0
  while i<len(s):
    for l in LET:
      if s.startswith(l,i): out.append(l);i+=len(l);break
    else:
      # fragment: take up to next letter start that makes the rest parse
      j=i+1
      while j<len(s) and not any(s.startswith(l,j) for l in LET): j+=1
      out.append(s[i:j]); i=j
  return out
def sym(w,q='A',lim=200000):
  c=list(map(int,w)); o=len(c); h=0; s=q; ops=[]
  for _ in range(lim):
    if s=='A' and h==o: ops.append('V'); h=o-1; s='C'; continue
    if s=='A' and h==o-3 and h>=1 and c[o-3:o]==[1,1,0]:
      ops.append('P'); c=c[:o-3]; o-=3; h=o-1; s='C'; continue
    if h>=o: return ('enter',)
    if h<0: return (''.join(map(str,c)),s,ops)
    tr=T[(s,c[h])]
    if tr is None: return ('halt',)
    c[h]=tr[0]; h+=tr[1]; s=tr[2]
  return ('loop',)
def symend(w,lim=10**6):
  c=list(map(int,w))+[0]*40; h=0; s='A'
  for _ in range(lim):
    if h<0: return (''.join(map(str,c)).rstrip('0'),s)
    if h>=len(c): c+= [0]*40
    tr=T[(s,c[h])]
    if tr is None: return ('halt',)
    c[h]=tr[0]; h+=tr[1]; s=tr[2]
  return ('loop',)
memo={}
class Halt(Exception): pass
def law(op,toks):
  """returns (out_tokens, ops_on_rest(chronological), nconsumed) ; toks is the full remaining list"""
  head='110' if op=='P' else ''
  for n in range(1,min(len(toks),6)+1):
    key=(op,tuple(toks[:n]),n==len(toks))
    if key in memo:
      r=memo[key]
      if r is not None: return r
      continue
    w=head+''.join(toks[:n])
    if n==len(toks):  # includes the end
      r=symend(w)
      if r[0]=='halt': raise Halt(key)
      if r[1]!='C': raise Exception(('endexit',key,r))
      res=(tok(r[0]),[],n); memo[key]=res; return res
    r=sym(w)
    if r[0]=='halt': raise Halt(key)
    if r[0]=='enter': memo[key]=None; continue
    if r[0]=='loop': raise Exception(('loop',key))
    if r[1]!='C': raise Exception(('exit',key,r))
    pre=r[0]
    res=(tok(pre),r[2],n); memo[key]=res; return res
  raise Exception(('nolaw',op,toks[:6]))
def applyV(k,toks):
  toks=list(toks); i=0
  while k>0:
    if i>=len(toks): raise Exception('ran off end')
    t=toks[i]
    if t=='1110': k*=2; i+=1; continue
    if t=='01110': i+=1; continue
    if t in ('000','010') and i<len(toks)-1:
      b=1 if t=='010' else 0; v=b+k; toks[i]=BIT[v%2]; k=v//2; i+=1; continue
    o,ops,n=law('V',toks[i:])
    toks=toks[:i]+o+applyops(ops,toks[i+n:]); k-=1
  return toks
def applyops(ops,toks):
  # ops chronological; compress V runs
  i=0
  while i<len(ops):
    if ops[i]=='V':
      j=i
      while j<len(ops) and ops[j]=='V': j+=1
      toks=applyV(j-i,toks); i=j
    else:
      toks=applyP(toks); i+=1
  return toks
def applyP(toks):
  o,ops,n=law('P',toks)
  return o+applyops(ops,toks[n:])
if __name__=='__main__':
  ws=[l.split()[1] for l in open('kw.txt') if not l.startswith(('HALT','odd'))]
  ok=0
  for a,b in zip(ws,ws[1:]):
    assert a.startswith('1110')
    Z=tok(a[4:]); Zn=''.join(applyP(Z))
    if Zn.rstrip('0')==b[4:].rstrip('0'): ok+=1
    else: print('MISMATCH'); print(a); print('1110'+Zn); print(b); break
  print('ok',ok,'of',len(ws)-1)
