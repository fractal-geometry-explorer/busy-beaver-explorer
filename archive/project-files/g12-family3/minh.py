import json, subprocess, os
from jump import Cfg
J=[json.loads(l) for l in open('jumps.jsonl')]
def dbits(d): return 1 if d[0]=='b' else 2
for i,j in enumerate(J[:-1]):
    cap=1<<sum(dbits(d) for d in j['digits']); room=cap-1-j['z']; left=(1<<j['m'])-1-j['iL']
    if room>=left: continue
    r=subprocess.run(['./segm',j['tape'],str(j['org']),str(j['B']),'D',str(j['B']),str(10**15),str(int(2e7)),'1'],capture_output=True,text=True,env=dict(os.environ,NEAR='1'))
    mh=[int(l.split()[1]) for l in r.stderr.split('\n') if l.startswith('MINH')][0]
    m=j['m']; lowdig=(mh-1)//3   # digit index containing cell mh (digit j at cells 1+3j..3+3j)
    print(f"jump {i} n={j['n']} m={m} B={j['B']} leftmost cell {mh} -> digit {lowdig}, i.e. {m-lowdig} low digits of L reachable")
