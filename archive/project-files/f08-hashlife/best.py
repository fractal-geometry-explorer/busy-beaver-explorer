import re,sys
best={}
for f in sys.argv[1:]:
  for l in open(f):
    if '::' not in l: continue
    j,o=l.split('::'); m=j.split()[0]
    mm=re.search(r' (\S+) sep=.*log10=([\d.]+)',o)
    if mm:
        r,lg=mm.group(1),float(mm.group(2))
        if r=='HALT': print("HALT!!",l.strip())
        if m not in best or lg>best[m][0]: best[m]=(lg,r,j.strip())
for m,v in sorted(best.items(),key=lambda x:-x[1][0]): print(f"{v[0]:7.2f} {v[1]:20s} {v[2]}")
