import json,glob,re,collections
st=json.load(open('st.json'))
rows=collections.defaultdict(list)
for f in glob.glob('out/*.txt'):
  for l in open(f):
    m=re.match(r'(\S+) mir(\d) hub (\S+) ev(\d+) full([\d.]+) cov([\d.]+) dbl(\d+) dig(\d+) cyc(\d+) \|(.*)',l)
    if not m or not(int(m[7]) and int(m[8])): continue
    if float(m[5])<0.4: continue
    sig=tuple(sorted(re.findall(r'\[n\d+ c\d+ p\d+:[01,]+\]',m[10])))
    # canonical: keep only letters of length<=6
    sig=tuple(s for s in sig if int(re.match(r'\[n(\d+)',s)[1])<=6)
    rows[sig].append((m[1],float(m[5]),m[3],m[2]))
out=[]
for sig,L in rows.items():
  ms={}
  for tm,f,hub,mir in L:
    if tm not in ms or f>ms[tm][0]: ms[tm]=(f,hub,mir)
  if len(ms)>=2: out.append((sig,ms))
out.sort(key=lambda x:-max(v[0] for v in x[1].values()))
for sig,ms in out:
  print(' '.join(sig))
  for tm,(f,hub,mir) in sorted(ms.items(),key=lambda x:-x[1][0]):
    print(f"   {f:.2f} {st.get(tm,'?')[:4]} {tm} m{mir} {hub}")
