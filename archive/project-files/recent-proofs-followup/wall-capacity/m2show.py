import subprocess,sys,collections
from itertools import groupby
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def phase(P,zs):
    p.stdin.write(f"{P} {zs}\n"); p.stdin.flush(); return p.stdout.readline().split()
def zmap(z):
    k,r=divmod(z,4); return 6*k+1 if r==1 else 6*k+7
def rle(P): return ' '.join(f"{k}{len(list(g))}" for k,g in groupby(P))
P='1'*14
import random; random.seed(int(sys.argv[2]))
for i in range(int(sys.argv[1])):
    res=random.choice([1,3]); base=4*len(P)+40; zs=base+res-(base%4)
    r=phase(P,zs)
    if r[0]=='HALT': print('HALT'); break
    c=int(r[1])-zmap(zs)
    print(i,res,c,r[2],rle(r[0])); P=r[0]
