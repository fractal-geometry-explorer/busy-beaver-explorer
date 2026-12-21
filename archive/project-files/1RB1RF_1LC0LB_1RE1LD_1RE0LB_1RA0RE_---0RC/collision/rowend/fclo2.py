exec(open('fclo.py').read().split('fr=[')[0])
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
memo={}
def st(F,op):
  if (F,op) not in memo: memo[(F,op)]=step(F,op)
  return memo[(F,op)]
seen=set(); todo=[(F,'C') for F in fr]; probs=[]; par={}
while todo and len(seen)<600:
  s=todo.pop(0)
  if s in seen: continue
  seen.add(s); F,ph=s
  ops=[('A','C'),('arr','E'),('E','E')] if ph=='C' else [('E','E'),(None,'C')]
  for op,nph in ops:
    if op is None: ns=(F,'C')
    else:
      r=st(F,op)
      if r[0]!='OK': probs.append((s,op,r)); continue
      ns=(r[1],nph)
    if ns not in seen:
      par.setdefault(ns,(s,op)); todo.append(ns)
def sh(F): return ' '.join(words(F))
print(len(seen),'states, pending',len(todo),'problems',len(probs))
for s,op,r in probs[:15]:
  path=[];x=s
  while x in par: path.append(par[x][1]); x=par[x][0]
  print(sh(s[0]),s[1],op,r[:3] if r[0]!='NOLANG' else r,'path from',sh(x[0]),''.join({'A':'a','E':'e','arr':'R',None:'|'}[p] for p in reversed(path)))
