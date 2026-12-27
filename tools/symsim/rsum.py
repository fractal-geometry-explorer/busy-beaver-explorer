# rsum.py FILE: compact view of the rules printed by epi_rules.py
import sys,re
def canon(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
CL={canon('1011101100'):'C',canon('1011'):'S',canon('10'):'T'}
def comp(line):
    out=[]
    for tok in line.split():
        m=re.match(r'\((\d+)\)\^(.+)$',tok)
        if m:
            w,e=m.groups()
            if e=='inf': continue
            c='L' if len(w)==23 else CL.get(canon(w),'?'+w)
            out.append('%s(%s)'%(c,e))
        else: out.append('·' if len(tok)<12 else '·%d·'%len(tok))
    s=' '.join(out)
    return re.sub(r'(· )+','· ',s)
if __name__=="__main__":
  rules=[];cur=None
  for l in open(sys.argv[1]):
      if l.startswith('RULE'): cur={'n':int(l.split()[1])}; rules.append(cur)
      elif cur is not None:
          t=l.strip()
          for key in ('FROM','TO','IF','REAL'):
              if t.startswith(key): cur[key]=t[len(key):].strip()
  for r in rules:
      if 'IF' not in r: continue
      cond,_,subs=r['IF'].partition('|')
      cond=' '.join(c for c in cond.split() if not c.endswith('>=0'))
      print('%3d %s\n    => %s\n    if %s | %s'%(r['n'],comp(r['FROM']),comp(r['TO']),cond,subs.replace('  (pinned)','').replace('  (a block ran out)','!').replace('  (residue class)','%').strip()))
