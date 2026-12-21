import json,re,os
J={j['id']:j for j in json.load(open('jobs.json'))}
rows=[]
for line in open('results.txt'):
    p=line.split()
    if len(p)<3: continue
    i,r,t=p; j=J[i]; log=open(i+'.log',errors='ignore').read()
    m=re.search(r'File "\./%s\.v", line (\d+)'%i,log)
    ln=int(m.group(1)) if m else None
    e=re.search(r'Error:\s*(.*)',log)
    err=(e.group(1)[:90] if e else ('timeout' if 'FAIL' in r else ''))
    ctx=''
    if ln:
        src=open('/home/user/fw/verify/%s.v'%i,errors='ignore').read().split('\n')
        for k in range(ln-1,-1,-1):
            mm=re.match(r'\s*(Lemma|Theorem|Hypothesis|Corollary|Fact)\s+([\w\']+)',src[k])
            if mm: ctx=mm.group(2); break
    rows.append((i,r,t,j['h'],j['f'],j['d'],j['mirror'],ctx,err))
for r in rows: print(*r,sep=' | ')
json.dump(rows,open('diag.json','w'))
