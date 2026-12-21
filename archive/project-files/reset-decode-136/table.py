import json,re,sys
rows=[]
for l in open(sys.argv[1]):
    d=json.loads(l); t=d['tape']; lo=d['lo']; hub=int(d['model'].split('key=(')[1].split(',')[0])
    if rows and abs(rows[-1][0]-d['steps'])<1e-6*d['steps']: rows[-1]=None or rows[-1]; continue
    best=(0,0)
    for m in re.finditer(r'(?:1110){4,}',t[hub-lo:]):
        if len(m.group())//4>best[1]: best=(m.start()+hub,len(m.group())//4)
    Lend=lo+len(t)-len(t.lstrip('0')); Rend=lo+len(t.rstrip('0'))-1
    rows.append((d['steps'],hub,best,Lend,Rend))
for i,(st,hub,b,le,re_) in enumerate(rows):
    nxt=rows[i+1][1] if i+1<len(rows) else None
    sh=(hub-nxt) if nxt is not None else None
    print('%.3e hub %5d  Z %5d len %3d phase %d  ends %5d %4d  shift %s'%(st,hub,b[0],b[1],(b[0]-hub)%4,le,re_,sh))
