import random,subprocess,sys,re
sys.path.insert(0,'/mnt/project-files/notes/item26')
from cap import N2
def val(s):
    m=re.fullmatch(r'cf(a*)',s)
    if m and len(m.group(1))>=2: return 2*len(m.group(1))-2
    m=re.fullmatch(r'c((?:fag)*)(fa)?',s)
    if m: return 2*(len(m.group(1))//3)+(0 if m.group(2) else -1)
    return s
random.seed(int(sys.argv[1]))
END='1001010110101'+'001'*3
for it in range(int(sys.argv[2])):
    L=[]; S=0
    while S<random.randint(2,14):
        j=random.choice([1,1,1,2,2]); L.append((j,random.randint(0,1))); S+=j
    W=''.join('1'+str(x)+'1'*(2*j-1)+'0' for j,x in L)+END
    r=subprocess.run(['./sigc','3000000000',W,'1'],capture_output=True,text=True,timeout=120).stdout
    if 'HALT' in r: continue
    n=N2(W); P=n//2; j=(P+1).bit_length()-1; d=P-(2**j-1)
    l0=r.splitlines()[1].split()
    print(j, d, n%2, val(l0[4]), l0[3], l0[4][:30])
