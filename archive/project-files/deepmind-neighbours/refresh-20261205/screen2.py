import json,itertools,collections,glob,sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/deepmind/neighbours')
from screen import transform, slots
src=json.load(open('proved.json'))
# file sizes for bulk classification
fcount=collections.Counter(s for v in src.values() for s in v)
H=[l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
st={}
for f in glob.glob('/home/user/busy-beaver-explorer/holdouts/*/status.json'):
    s=json.load(open(f)); st[s['machine']]=s.get('decision')
open_=[h for h in H if st.get(h) not in('nonhalting','halts')]
H515=set(l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_515.txt') if l.strip())
idx=collections.defaultdict(list)
for d in src:
    s=slots(d)
    for i in range(12): idx['|'.join(s[:i]+['*']+s[i+1:])].append(d)
res=[]
for h in open_:
    seen=set()
    for perm in itertools.permutations(range(6)):
        for flip in (0,1):
            t=transform(h,perm,flip); s=slots(t)
            for i in range(12):
                for d in idx.get('|'.join(s[:i]+['*']+s[i+1:]),[]):
                    if (d,t) in seen: continue
                    seen.add((d,t)); sd=slots(d)
                    diff=[x for x in range(12) if sd[x]!=s[x]]
                    res.append(dict(holdout=h,in515=h in H515,frame=t,start="ABCDEF"[perm[0]],mirror=bool(flip),proved=d,
                        sources=src[d],bulk=all(fcount[x]>20 for x in src[d]),
                        changed=[dict(slot="ABCDEF"[x//2]+str(x%2),proved=sd[x],holdout=s[x]) for x in diff]))
json.dump(res,open('matches.json','w'),indent=1)
print(len(open_),len(res))
