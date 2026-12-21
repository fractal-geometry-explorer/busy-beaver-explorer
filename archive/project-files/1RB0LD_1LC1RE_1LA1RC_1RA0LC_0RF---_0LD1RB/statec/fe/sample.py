import subprocess,math,sys,shutil
st=sys.argv[1]; segs=int(sys.argv[2]); sec=sys.argv[3]
def stats():
    L=open(st).read().split('\n')
    def items(tag):
        i=[k for k,x in enumerate(L) if x.startswith(tag+' ')][0]; n=int(L[i].split()[1])
        return [(w,int(c,16)) for w,c in (x.split() for x in L[i+1:i+1+n])]
    l=items('L'); r=items('R')
    big=[c for w,c in l+r if c>1000]
    far=[c for w,c in r if c>1000][:3]
    return len(big), max(math.log10(c) for c in big), far
for i in range(segs):
    subprocess.run(['./fe','run',st,sec],capture_output=True)
    print(i,stats(),flush=True)
