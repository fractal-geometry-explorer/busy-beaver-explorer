import json,re,os,sys,collections
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'known.py')).read())
TMr=re.compile(r'[01-][LR-][A-F-][01-][LR-][A-F-](?:_[01-][LR-][A-F-][01-][LR-][A-F-]){5}')
grp={}
for g in json.load(open(R+'groups.json')):
    for m in g['machines']: grp[m]=g['group']
# co-mention: any file in holdouts/ (top-level md/json and each machine's README/explainer md)
co=collections.defaultdict(set)
for root,ds,fs in os.walk(R):
    for fn in fs:
        if not fn.endswith(('.md','.json','.lean','.txt')): continue
        p=os.path.join(root,fn)
        if os.path.getsize(p)>5e6: continue
        try: s=open(p,errors='ignore').read()
        except: continue
        ms=set(TMr.findall(s))
        if len(ms)>40: continue   # big lists say nothing about a pair
        for m in ms: co[m].add(p)
res=json.load(open(sys.argv[1]))
out=[]
for c,a,b,na,nb in res:
    tag=[]
    if f(a)==f(b): tag.append('known-eqv')
    if grp.get(a) and grp.get(a)==grp.get(b): tag.append('group '+grp[a])
    sh=co[a]&co[b]
    if sh: tag.append('co-mentioned(%d)'%len(sh))
    sim=c/min(na,nb) if min(na,nb) else 0
    out.append(dict(score=c,sim=round(sim,3),a=a,b=b,na=na,nb=nb,tags=tag,ga=grp.get(a),gb=grp.get(b)))
json.dump(out,open(sys.argv[2],'w'),indent=0)
new=[o for o in out if not o['tags']]
print(len(out),'pairs;',len(new),'with no known link')
for o in new[:int(sys.argv[3]) if len(sys.argv)>3 else 40]: print(o['score'],o['sim'],o['a'],o['ga'],o['b'],o['gb'])
