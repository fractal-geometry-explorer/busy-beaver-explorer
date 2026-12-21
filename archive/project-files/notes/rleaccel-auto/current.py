import json,re,os,math
ms=[l.split()[1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
R=re.compile(r'no halt (?:in|before)(?: step)?(?: the first)? (?:([\d.]+)\s*(?:&middot;|&times;|·|×)\s*)?10<sup>([\d,]+)</sup>',re.I)
R2=re.compile(r'no halt (?:in|before)(?: step)?(?: the first)? ([\d.]+)e(\d+)',re.I)
out={}
for m in ms:
    p=f'holdouts/{m}/status.json'
    if not os.path.exists(p): out[m]={'best':None,'missing':True}; continue
    st=json.load(open(p)); best=None; bt=None
    for c in st.get('claims',[]):
        if c.get('level') not in ('kernel','native','trusted'): continue
        t=c.get('title','')
        for g in R.finditer(t):
            v=int(g.group(2).replace(',',''))+(math.log10(float(g.group(1))) if g.group(1) else 0)
            if best is None or v>best: best,bt=v,t
        for g in R2.finditer(t):
            v=int(g.group(2))+math.log10(float(g.group(1)))
            if best is None or v>best: best,bt=v,t
    out[m]={'best':best,'title':bt}
json.dump(out,open('/tmp/claude-0/sc/current.json','w'),indent=0)
print(sum(1 for v in out.values() if v['best'] is None),'without depth')
