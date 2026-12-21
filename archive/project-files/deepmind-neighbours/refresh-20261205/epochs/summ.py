import re,math,sys
def c(x):
    x=int(x); return str(x) if x<10**6 else f"~2^{math.log2(x):.2f}"
for line in open(sys.argv[1]):
    if not line.startswith('macro'): continue
    f=line.split()
    n=f[4];tp=f[5];wall=c(f[7].split('=')[1]);dig=f[8].split('=')[1];dr=f[9]
    top=' '.join(re.sub(r'\^(\d+)',lambda m:'^'+c(m.group(1)),t) for t in f[11:])
    print(n,tp,'wall',wall,'dig',dig[:40],dr,'|',top[:150])
