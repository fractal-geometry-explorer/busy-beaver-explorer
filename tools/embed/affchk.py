import json,subprocess,collections,sys
# usage: affchk.py aff.json BB6_holdouts_608.txt ids5.txt tapeat_binary
nm={int(l.split()[0]):l.split()[1] for l in open(sys.argv[2])}
for l in open(sys.argv[3]):
    p=l.split(); nm[int(p[0])]=p[1]
d=[x for x in json.load(open(sys.argv[1])) if not x['same'] and x['n']>=20]
seen=set();rows=[]
for x in d:
    k=(x['A'],x['B'])
    if k in seen: continue
    seen.add(k)
    t=x['last'][0]
    o=subprocess.run([sys.argv[4],nm[x['A']],str(t)],capture_output=True,text=True,timeout=120).stdout.split('\n')[1]
    toks=[z for z in o.replace('[H]',' ').split()]
    c=collections.Counter(int(z[2:]) for z in toks if z.startswith('1^'))
    rich=sum(1 for v in c.values() if v>=2)
    rows.append((rich,x['n'],nm[x['A']],nm[x['B']],dict(c.most_common(4))))
rows.sort(key=lambda r:(-r[0],-r[1]))
for r in rows[:25]: print(*r)
print(len(rows),'pairs;', sum(1 for r in rows if r[0]>=2),'with >=2 repeated 1-run lengths')
