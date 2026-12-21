import os,re,json,sys,collections
DM=sys.argv[1]; REPO=sys.argv[2]
hold=[l.split()[1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if len(l.split())>1]
print(len(hold))
hs=set(hold)
pat=re.compile(r'[01][LR][A-F]|---|HHH')
found=collections.defaultdict(list)
for root,_,fs in os.walk(DM):
  for f in fs:
    p=os.path.relpath(os.path.join(root,f),DM)
    m=re.search(r'M_([0-9A-FLRH_]+)\.lean$',f)
    if m:
      name=m.group(1).replace('HHH','---')
      found[name].append(p)
# A6
found['1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---'].append('A6/')
shared={k:v for k,v in found.items() if k in hs}
print(len(found),len(shared))
c=collections.Counter()
for k,v in shared.items(): c[tuple(sorted(set(x.split('/')[0] if '/' in x else 'top' for x in v)))]+=1
print(c)
json.dump(shared,open('shared.json','w'),indent=1,sort_keys=True)
