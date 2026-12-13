import json,glob,re,sys
st=json.load(open('st.json'))
best={}
for f in glob.glob('out/*.txt'):
  for l in open(f):
    m=re.match(r'(\S+) mir(\d) hub (\S+) ev(\d+) full([\d.]+) cov([\d.]+) dbl(\d+) dig(\d+) cyc(\d+) \|(.*)',l)
    if not m: continue
    tm=m[1]; full=float(m[5]); dbl=int(m[7]); dig=int(m[8])
    if not(dbl and dig): continue
    key=(full,float(m[6]))
    if tm not in best or key>best[tm][0]: best[tm]=(key,m[2],m[3],m[10][:150])
L=sorted(best.items(),key=lambda x:-x[1][0][0])
for tm,(k,mir,hub,d) in L[:int(sys.argv[1])]:
  print(f"{k[0]:.2f} {k[1]:.2f} {st.get(tm,'?')[:4]:4} {tm} m{mir} {hub} {d}")
