import re,os,sys,json,collections
VER='/tmp/up/verify'
PAT=re.compile(r'[01][LR][A-F][01-][LR-][A-F-](?:_[-01][-LR][-A-F][-01][-LR][-A-F]){5}|---[01-][LR-][A-F-](?:_[-01][-LR][-A-F][-01][-LR][-A-F]){5}')
def parse(s):
    rows=s.split('_'); t=[]
    for r in rows:
        t.append([None if r[i:i+3]=='---' else (r[i],r[i+1],r[i+2]) for i in (0,3)])
    return t
def relabel(t):
    order=[0]; i=0
    while i<len(order):
        for c in t[order[i]]:
            if c:
                q=ord(c[2])-65
                if q<len(t) and q not in order: order.append(q)
        i+=1
    for q in range(len(t)):
        if q not in order: order.append(q)
    mp={q:k for k,q in enumerate(order)}
    out=[]
    for q in order:
        r=''
        for c in t[q]:
            r+='---' if c is None else c[0]+c[1]+chr(65+mp[ord(c[2])-65])
        out.append(r)
    return '_'.join(out)
def mirror(t): return [[None if c is None else (c[0],'R' if c[1]=='L' else 'L',c[2]) for c in r] for r in t]
def canon(s):
    t=parse(s); a=relabel(t); b=relabel(mirror(t))
    # TNF wants first move R
    return a if a[1]=='R' or a[0:3]=='---' else b if b[1]=='R' else min(a,b)
hold=[l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
hc={canon(h):h for h in hold}
assert len(hc)==len(hold), (len(hc),len(hold))
occ=collections.defaultdict(set)   # canon -> files
pairs=[]  # (a,b,file,module)
for root,_,fs in os.walk(VER):
    for f in fs:
        if not f.endswith('.v'): continue
        p=os.path.join(root,f); rel=os.path.relpath(p,VER)
        txt=open(p,errors='replace').read()
        for m in set(PAT.findall(txt)):
            try: occ[canon(m)].add(rel)
            except Exception as e: pass
        # modules with tm and tm'
        for mod in re.finditer(r'Module (\w+)\.(.*?)End \1\.',txt,re.S):
            body=mod.group(2)
            a=re.search(r'Definition tm\s*:=[^"]*"([^"]+)"',body)
            b=re.search(r"Definition tm'\s*:=[^\"]*\"([^\"]+)\"",body)
            if a and b and re.search(r"halts tm\b[^\n]*<->[^\n]*halts tm'",body):
                try: pairs.append((canon(a.group(1)),canon(b.group(1)),rel,mod.group(1)))
                except Exception: pass
print('pairs',len(pairs),'distinct canon strings',len(occ))
par={}
def find(x):
    par.setdefault(x,x)
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
for a,b,_,_ in pairs: par[find(a)]=find(b)
cls=collections.defaultdict(set)
for x in list(par): cls[find(x)].add(x)
res={}
for c,h in hc.items():
    entry={'files':sorted(occ.get(c,[]))}
    if c in par:
        mem=cls[find(c)]
        entry['class']={m:{'holdout':hc.get(m),'files':sorted(occ.get(m,[]))} for m in mem if m!=c}
        entry['pairs']=[(a,b,f,mo) for a,b,f,mo in pairs if a in mem and b in mem]
    res[h]=entry
json.dump(res,open('/tmp/eqscan/res.json','w'),indent=1)
