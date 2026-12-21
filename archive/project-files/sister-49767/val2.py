import val, random, collections, sys
SH={('0','0110101'),('000','0110111'),('0000','0110101'),('0000','0110111'),('0001','0110101'),('0001','0110111'),('001','0110111'),('1','0110101'),('1000','0110101'),('1000','0110111'),('1001','0110101'),('1001','0110111')}
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
pairs=collections.Counter(); bad=collections.Counter(); runs=0
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 60):
    H=random.choice(val.HD); n=random.randint(3,14); N=random.randint(2**5,2**16)
    r=val.rb.rebuild(H,n,N)
    if r[0]!='OK' or r[1]>3_000_000: continue
    vis,why,s=val.trace(H,n,N,r[1]+1); runs+=1
    sh=[(v[1],v[2]) for v in vis]
    for a,b in zip(sh,sh[1:]):
        pairs[(a,b)]+=1
    for x in sh[1:]:
        if x not in SH and x[0]!='': bad[x]+=1
print("runs",runs,"bad",bad)
for (a,b),c in sorted(pairs.items()): print(f"{a[0]:>4}/{a[1][-3:]} -> {b[0]:>4}/{b[1][-3:]}  {c}")
