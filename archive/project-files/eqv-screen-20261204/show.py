import json,known,sys
v=json.load(open('verified.json'))
hold=set(l.split()[1] for l in open('/mnt/project-files/BB6_holdouts_608.txt'))
th=float(sys.argv[1]) if len(sys.argv)>1 else 0.9
for n,a,b,s in v:
    best=max(s.items(),key=lambda kv: min(x[0] if x else 0 for x in kv[1]))
    q=min(x[0] if x else 0 for x in best[1])
    if q<th: continue
    k='KNOWN' if known.comp(a,b) else ('mention' if frozenset((a,b)) in known.mention else 'NEW')
    print(n,k,best[0],[x[:4] for x in best[1]],a,'H' if a in hold else '-',b,'H' if b in hold else '-')
