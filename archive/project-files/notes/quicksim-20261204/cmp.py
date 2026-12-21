import os, re, json, glob, math, sys
J='/mnt/project-files/jobs/quicksim-6aa0e12-sweep-497/gen'
G=sorted(glob.glob(J+'/*/res'))[-1] if len(sys.argv)<2 or sys.argv[1]=='-' else sys.argv[1]
import sys; sys.path.insert(0,'/tmp/qs'); from maxclaim import best
acc={}
for r in json.load(open('/home/user/busy-beaver-explorer/holdouts/accel_runs.json'))['runs']:
    acc[r['machine']]=max(acc.get(r['machine'],0), r['log10'])
def spanlog(s):
    m=re.search(r'\((\d+)\)', s)
    if m: return math.log10(max(int(m.group(1)),1))
    m=re.fullmatch(r'[\d_]+', s.strip())
    if m: return math.log10(max(int(s.strip().replace('_','')),1))
    m=re.search(r'10\^(\d+(?:\.\d+)?)', s)
    return float(m.group(1)) if m else None
rows=[]
for f in os.listdir(G):
    h=open(os.path.join(G,f)).readline().rstrip('\n').split('\t')
    sp=h[3][5:]
    b=best(h[0])[0]
    rows.append((h[0],h[1],sp,spanlog(sp),h[4],h[5],round(b,1) if b else None))
from collections import Counter
print(Counter(r[1] for r in rows))
rows.sort(key=lambda r:-(r[3] if r[3] is not None else 1e9))
for r in rows[:int(sys.argv[2]) if len(sys.argv)>2 else 30]: print(r[0],r[1],'%.1f'%r[3] if r[3] else r[2],r[4],r[5],r[6],sep='\t')
