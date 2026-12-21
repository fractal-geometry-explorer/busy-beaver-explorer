import re,os,json,collections
exec(open('scan.py').read().split("hold=[")[0].replace("VER='/tmp/up/verify'",""))
hold=[l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
hc={canon(h):h for h in hold}
ext=json.load(open('/home/user/busy-beaver-explorer/holdouts/external.json'))['machines']
for n in sorted(os.listdir('prs'),key=int):
    hits=collections.defaultdict(set); pairs=[]
    for root,_,fs in os.walk('prs/'+n):
        for f in fs:
            txt=open(os.path.join(root,f),errors='replace').read()
            for m in set(PAT.findall(txt)):
                try: c=canon(m)
                except Exception: continue
                if c in hc: hits[hc[c]].add(f)
            for mod in re.finditer(r'Module (\w+)\.(.*?)End \1\.',txt,re.S):
                b=mod.group(2)
                a=re.search(r'Definition tm\s*:=[^"]*"([^"]+)"',b); bb=re.search(r"Definition tm'\s*:=[^\"]*\"([^\"]+)\"",b)
                if a and bb and re.search(r"halts tm\b[^\n]*<->[^\n]*halts tm'",b):
                    try: pairs.append((canon(a.group(1)),canon(bb.group(1)),f))
                    except Exception: pass
    hp=[(hc.get(a,a),hc.get(b,b),f) for a,b,f in pairs if a in hc or b in hc]
    if hits or hp:
        print('PR',n)
        for h,fs in hits.items(): print('  mentions',h,sorted(fs)[:3],'| ext:',[k for k in ext[h] if k!='tracker'])
        for p in hp: print('  EQV',p)
