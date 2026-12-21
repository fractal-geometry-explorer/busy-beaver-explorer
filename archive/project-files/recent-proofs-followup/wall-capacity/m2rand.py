import subprocess,sys,collections,random
from itertools import groupby
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def phase(P,zs):
    p.stdin.write(f"{P} {zs}\n"); p.stdin.flush(); return p.stdout.readline().split()
def rle(P): return ' '.join(f"{k}{len(list(g))}" for k,g in groupby(P))
random.seed(int(sys.argv[2])); c=collections.Counter(); ex=[]
for t in range(int(sys.argv[1])):
    n=random.randint(0,6)
    P='1'*6+''.join('0'*(2*random.randint(1,int(sys.argv[3])))+'1'*(int(sys.argv[5])*random.randint(1,int(sys.argv[4]))) for _ in range(n))
    for res in (1,3):
        base=4*len(P)+40; zs=base+res-(base%4)
        r=phase(P,zs)
        if r[0]=='HALT': c['halt']+=1; ex.append((rle(P),res))
        else: c['ok']+=1
print(c, ex[:10])
