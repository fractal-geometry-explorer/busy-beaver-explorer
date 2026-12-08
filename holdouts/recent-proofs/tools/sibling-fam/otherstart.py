"""For every open holdout and every other start state s: do the run from A and the run of the same table from s
share a configuration (up to a shift) in N steps?  usage: python3 otherstart.py N  (needs ./cfgmatch from
tools/c/cfgmatch.c)"""
import json,glob,os,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
N=int(sys.argv[1])
S="ABCDEF"
ms=[f.split('/')[-2] for f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../')+'*/status.json')
    if json.load(open(f)).get('decision','open')=='open']
def swap(m,s):
    p={c:c for c in S}; p['A']=s; p[s]='A'
    rows=m.split('_'); new=['']*6
    for i,r in enumerate(rows):
        r2=''.join(p.get(ch,ch) if j%3==2 else ch for j,ch in enumerate(r))
        new[S.index(p[S[i]])]=r2
    return '_'.join(new), ''.join(p[c] for c in S)
jobs=[(m,s)+swap(m,s) for m in ms for s in "BCDEF"]
def go(j):
    m,s,m2,mp=j
    o=subprocess.run(['./cfgmatch',m,m2,mp,'0',str(N)],capture_output=True,text=True).stdout.strip()
    return m,s,m2,o
with ThreadPoolExecutor(4) as ex:
    for m,s,m2,o in ex.map(go,jobs):
        if not o.startswith('0'): print(m,s,m2,o,flush=True)
print('done',len(jobs))
