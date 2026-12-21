import re,os,glob,json,collections
P=re.compile(r'(?:[01][LR][A-FHZ]|---|HHH){2}(?:_(?:[01][LR][A-FHZ]|---|HHH){2}){5}')
def norm(t): return re.sub(r'[01][LR][HZ]|HHH','---',t)
src=collections.defaultdict(set)
for root,tag in [('/tmp/up/ccz/verify','busycoq69c20cb'),('/mnt/project-files/busycoq-prs','busycoqPR')]:
    for f in glob.glob(root+'/**/*',recursive=True):
        if not (f.endswith('.v') or f.endswith('.txt') or f.endswith('.md')) or os.path.getsize(f)>50_000_000: continue
        if root.endswith('prs') and not f.endswith('.v'): continue
        try: txt=open(f,errors='ignore').read()
        except: continue
        rel=os.path.relpath(f,root)
        for t in set(P.findall(txt)): src[norm(t)].add(f"{tag}:{rel}")
for f in glob.glob('/tmp/up/cryptids/BusyBeaver/BB6/*/M_*.lean'):
    t=os.path.basename(f)[2:-5]
    if P.fullmatch(t): src[norm(t)].add('cryptids:'+f.split('/BB6/')[1])
st={}
for f in glob.glob('/home/user/busy-beaver-explorer/holdouts/*/status.json'):
    s=json.load(open(f)); d=s.get('decision')
    if d in('nonhalting','halts'): src[s['machine']].add(f"here:{d}:{s.get('decision_level')}")
json.dump({k:sorted(v) for k,v in src.items()},open('proved.json','w'))
print(len(src))
