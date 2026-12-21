import sys; sys.path.insert(0,'.')
from scan import parse
from tok import round_, show
res={}
for c in ['"0"','"1"','"10"','"00"','"11"','"110"']:
  for g in range(0,7):
    for r in range(0,6):
      for tail in ['| 1 | 1 | 1 | 1','| 3 | 11 | 3 | 11 | 1']:
        rr = ('%d '%r) if r else ''
        gg = ('%d '%g) if g else ''
        s='30 | 5 %s %s| 1 "1110" %s%s'%(c,gg,rr,tail)
        t=parse(s); out='ok'
        for k in range(60):
            t,st=round_(t)
            if t is None: out='HALT@%d'%k; break
        res[s]=out
        if out!='ok': print(s, out)
print(len(res))
