import json,sys
J=[json.loads(l) for l in open('jumps.jsonl')]
T={('A','0'):('1','R','B'),('A','1'):('1','L','E'),('B','0'):('1','R','C'),('B','1'):('1','L','D'),
   ('C','0'):('1','R','D'),('C','1'):('0','L','F'),('D','0'):('0','L','A'),('D','1'):('0','R','D'),
   ('E','1'):('1','L','B'),('F','0'):('0','L','D'),('F','1'):('1','L','F')}
def load(i):
  j=J[i]; tp={}
  for k,ch in enumerate(j['tape']): tp[j['org']+k]=ch
  return j,tp
def run(tp,h,s,B,maxev=1,maxsteps=10**7,log=None):
  """run until D arrives at B from the right (h was > B+3 since last event)"""
  ev=0; far=False; st=0
  while st<maxsteps:
    c=tp.get(h,'0')
    if (s,c) not in T: return 'HALT',st,h,s
    w,d,ns=T[(s,c)]; tp[h]=w
    if log is not None: log.append((h,s,c))
    h+= 1 if d=='R' else -1; s=ns; st+=1
    if h>B+3: far=True
    if far and h==B and s=='D':
      ev+=1; far=False
      if ev>=maxev: return 'EV',st,h,s
  return 'MAX',st,h,s
def pr(tp,a,b): return ''.join(tp.get(c,'0') for c in range(a,b))
