import model, collections,sys
from model import *
seq=[]; R=[0]
orig=model.law
def law2(op,toks):
  r=orig(op,toks)
  o,ops,n=r
  if n==len(toks): seq.append((R[0],op,' '.join(toks),' '.join(o)))
  return r
model.law=law2
ws=[l.split()[1] for l in open('kw.txt')]
Z=tok(ws[0][4:])
for r in range(int(sys.argv[1])):
  R[0]=r
  Z=model.applyP(Z); Z=tok(''.join(Z).rstrip('0'))
# print non-trivial visits with context
for i,s in enumerate(seq):
  if s[2]!='01' or s[1]=='P':
    print(i, s, '| prev', seq[i-1][:3] if i else None, '| next', seq[i+1][:3] if i+1<len(seq) else None)
print(len(seq))
