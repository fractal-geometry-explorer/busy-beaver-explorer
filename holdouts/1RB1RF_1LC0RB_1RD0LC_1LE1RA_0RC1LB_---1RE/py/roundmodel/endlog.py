import model, collections
from model import *
log=collections.Counter(); vlog=collections.Counter()
orig=model.law
def law2(op,toks):
  r=orig(op,toks)
  o,ops,n=r
  if n==len(toks): (log if op=='P' else vlog)[tuple(toks)]+=1
  return r
model.law=law2
ws=[l.split()[1] for l in open('kw.txt')]
Z=tok(ws[0][4:])
for r in range(1500):
  Z=model.applyP(Z); Z=tok(''.join(Z).rstrip('0'))
print('P at end:',log); print('V at end:',vlog.most_common())
