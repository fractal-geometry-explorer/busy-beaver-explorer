import glob,os,collections,json,itertools
st=json.load(open('st.json'))
H=collections.defaultdict(set); cnt={}
for f in glob.glob('sk/*.txt'):
  m=os.path.basename(f)[:-4]; hs=open(f).read().split(); cnt[m]=len(hs)
  for h in hs: H[h].add(m)
pairs=collections.Counter()
for h,ms in H.items():
  if 2<=len(ms)<=4:
    for a,b in itertools.combinations(sorted(ms),2): pairs[(a,b)]+=1
rel=json.load(open('../../../related.json'))
known=set()
for k in ['same_table','same_run','slowed','same_tapes']:
  for x in rel[k]:
    ms=x.get('machines') or []
    for a,b in itertools.combinations(sorted(ms),2): known.add((a,b))
eq=json.load(open('../../../equivalences.json'))['relations']
for x in eq:
  for a,b in itertools.combinations(sorted(x['machines']),2): known.add((a,b))
for (a,b),c in pairs.most_common(60):
  sim=c/min(cnt[a],cnt[b])
  print(c, f"{sim:.2f}", 'KNOWN' if (a,b) in known else 'new  ', st.get(a,'?')[:4],a, st.get(b,'?')[:4],b)
print('---- high similarity, any count')
for (a,b),c in pairs.items():
  sim=c/min(cnt[a],cnt[b])
  if sim>=0.5 and c>=4 and (a,b) not in known and 'open' in (st.get(a),st.get(b)):
    print(c, f"{sim:.2f}", st.get(a,'?')[:4],a, st.get(b,'?')[:4],b)
