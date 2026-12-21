"""Collect accel51 results into one table (TSV + markdown)."""
import json, glob, re, math
B='/mnt/project-files/accel51/'
rows=[l.split() for l in open(B+'src/machines51.txt') if l.strip()]
res=json.load(open(B+'batch1_results.json'))
for pat in ['accel51-bj-s*']:
    for d in sorted(glob.glob('/mnt/project-files/jobs/'+pat)):
        g=sorted(glob.glob(d+'/gen/*'))
        if g:
            try: res.update(json.load(open(g[-1]+'/results.json')))
            except Exception as e: print(d,e)
plain={}
for l in open('/mnt/project-files/notes/upstream-lessons/plain-sim-only-51.txt'):
    if l.startswith('#'): continue
    m=re.search(r'(1RB\S+)\s+\|',l)
    if m: f=l.split(); plain[m.group(1)]=(f[1] if f[0]!='Collatz-like' else f[3], l.split('|')[1].strip())
out=[]
for m,g in rows:
    a=res.get(m+'|auto',{}); b=res.get(m+'|blockjump',{})
    out.append(dict(machine=m,group=g,status_log10=plain[m][0] if m in plain else '',family=plain.get(m,('',''))[1],
        auto=a.get('log10'), auto_setting=a.get('setting'), bj=b.get('log10'), bj_jumps=b.get('jumps')))
json.dump(out,open(B+'summary.json','w'),indent=1)
for r in out: print(r['group'],r['machine'],r['status_log10'],r['auto'],r['bj'])
