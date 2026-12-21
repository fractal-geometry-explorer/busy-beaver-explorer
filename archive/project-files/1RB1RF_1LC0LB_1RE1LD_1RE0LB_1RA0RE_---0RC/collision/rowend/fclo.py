import itertools, sys
exec(open('send1.py').read())
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
ENC={v:k for k,v in DEC.items()}
LMAX=int(sys.argv[1]) if len(sys.argv)>1 else 4
TAILS=[]
for L in range(LMAX+1):
  for T in itertools.product('012',repeat=L):
    for j in range(-1,L):
      T2=list(T)
      if j>=0:
        if j==0 or T2[j-1]!='0' or any(d!='1' for d in T2[:j-1]): continue
        T2[j]+='*'
      TAILS.append(T2)
def words(s): return [s[i:i+4] for i in range(0,len(s),4)]
def inlang(ws):
  ds=[]
  for w in ws:
    if w not in DEC: return False
    ds.append(DEC[w])
  marks=[i for i,d in enumerate(ds) if d.endswith('*')]
  if len(marks)>1: return 'multi'
  for i in marks:
    if i==0 or ds[i-1]!='0' or any(d!='1' for d in ds[:i-1]): return False
  return True
def apply(F,op,T):
  X=F+''.join(ENC[d] for d in T)
  if op=='arr': return ('B',0,X and '11100010'+X or '11100010')
  r=send(0 if op=='A' else 4,[int(c) for c in X])
  if len(r)<3: return r
  return (r[0],r[1],''.join(map(str,r[2])))
def step(F,op):
  outs=[]; zws=set()
  for T in TAILS:
    r=apply(F,op,T)
    if r[0]!='B' : return ('BAD',r[0],' '.join(T))
    zw=r[1]
    if len(r[2])%4: return ('ODD',' '.join(T))
    outs.append((T,words(r[2]))); zws.add(r[1])
  if len(zws)>1: return ('ZWVAR',zws)
  n=max(len(w) for _,w in outs)+2
  outs=[(T,w+['1001']*(n-len(w))) for T,w in outs]
  p=0
  while p<n and all(w[p]==outs[0][1][p] for _,w in outs): p+=1
  # strip trailing digit words of common prefix
  while p>0 and outs[0][1][p-1] in ('1000','1001','1011'): p-=1
  if p==n-2 and False: pass
  for q in range(p,-1,-1):
    ok=all(inlang(w[q:])==True for _,w in outs)
    if ok:
      return ('OK',''.join(outs[0][1][:q]))
  bad=[(T,w) for T,w in outs if inlang(w[p:])!=True][:3]
  return ('NOLANG',''.join(outs[0][1][:p]),[(' '.join(T),' '.join(DEC.get(x,'['+x+']') for x in w[p:p+8])) for T,w in bad])
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
seen={}; todo=list(fr)
while todo and len(seen)<400:
  F=todo.pop(0)
  if F in seen: continue
  seen[F]={}
  for op in ('A','E','arr'):
    r=step(F,op); seen[F][op]=r
    if r[0]=='OK':
      if r[1] not in seen: todo.append(r[1])
def sh(F): return ' '.join(words(F))
for F,d in seen.items():
  print(sh(F),'|',' ; '.join('%s->%s'%(op,(sh(r[1]) if r[0]=='OK' else r)) for op,r in d.items()))
print(len(seen),'fronts; pending',len(todo))
