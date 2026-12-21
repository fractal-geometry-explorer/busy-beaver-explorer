import sys
exec(open('fclo.py').read().split('fr=[')[0])
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
NMIN=int(sys.argv[2])
memo={}
def st(F,op):
  if (F,op) not in memo: memo[(F,op)]=step(F,op)
  return memo[(F,op)]
# state (F, ph, n): ph C = carrying, E = visiting with n E-sends done (capped at NMIN)
seen=set(); todo=[(F,'E',NMIN) for F in fr]; probs=[]; par={}
while todo and len(seen)<int(sys.argv[3]):
  s=todo.pop(0)
  if s in seen: continue
  seen.add(s); F,ph,n=s
  ops=[('A',('C',0)),('arr',('E',0)),('E',('E',1))] if ph=='C' else [('E',('E',min(n+1,NMIN)))]+([(None,('C',0))] if n>=NMIN else [])
  for op,(nph,nn) in ops:
    if op is None: ns=(F,'C',0)
    else:
      r=st(F,op)
      if r[0]!='OK': probs.append((s,op,r)); continue
      ns=(r[1],nph,nn)
    if ns not in seen:
      par.setdefault(ns,(s,op)); todo.append(ns)
def sh(F): return ' '.join(words(F))
fronts=set(x[0] for x in seen)
print(len(seen),'states',len(fronts),'fronts, pending',len(todo),'problems',len(probs))
for s,op,r in probs[:12]:
  path=[];x=s
  while x in par: path.append(par[x][1]); x=par[x][0]
  print(sh(s[0]),s[1:],op,r,'path from',sh(x[0]),''.join({'A':'a','E':'e','arr':'R',None:'|'}[p] for p in reversed(path)))
for F in sorted(fronts,key=len): print(sh(F))
