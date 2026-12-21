import collections,sys
Z=int(sys.argv[1])
zones=collections.Counter(); first={}
for n,l in enumerate(open(sys.argv[2])):
    p=l.split(); s=p[4]
    if not(len(s)%2==0 and all(s[k:k+2] in('10','00') for k in range(0,len(s),2))): continue
    b=''.join('1' if s[k:k+2]=='00' else '0' for k in range(0,len(s),2))
    if b[-1]!='1': continue
    z=b[:Z]
    # phase of bulk lattice relative to left end: first bulk defect position mod 3 beyond Z
    idx=[i for i,c in enumerate(b) if c=='1' and Z<=i<len(b)-3]
    ph=idx[0]%3 if idx else '-'
    zones[(z,ph)]+=1
    first.setdefault((z,ph),n)
print(len(zones))
new=sorted(first.values())
print('first-seen line numbers of zones (last 10):',new[-10:])
