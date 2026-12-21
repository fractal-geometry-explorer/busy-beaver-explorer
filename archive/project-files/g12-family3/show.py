import json,sys
J=[json.loads(l) for l in open('jumps.jsonl')]
def show(i):
  j=J[i]; t=j['tape']; o=j['org']; B=j['B']
  g=lambda c: t[c-o] if 0<=c-o<len(t) else '0'
  out=''; c=B
  for d in j['digits']:
    if d[1]>c: out+=' ['+''.join(g(x) for x in range(c,d[1]))+']'
    w=4 if d[0]=='w' else 1
    out+=' '+''.join(g(x) for x in range(d[1],d[1]+w)); c=d[1]+w
  out+=' | '+''.join(g(x) for x in range(c,o+len(t)))
  print(i,'n',j['n'],'B',B,'m',j['m'],'iL',j['iL'],'z',j['z']); print('  ',out)
for a in sys.argv[1:]: show(int(a))
