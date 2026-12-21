from fst import *
import sys
d=int(sys.argv[1])
try:
  S=explore([(3,(1,1)),(2,(1,0,1,0))],d)
except Over as e:
  print('over',e); raise SystemExit
print(len(S))
for s,v in sorted(S.items()):
  print('ABCDEF'[s[0]],''.join(map(str,s[1])), {t:(r if r[0]=='halt' else ('ABCDEF'[r[0]],''.join(map(str,r[1])),''.join(map(str,r[2])),r[3])) for t,r in v.items()})
