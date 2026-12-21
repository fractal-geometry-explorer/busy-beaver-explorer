import random,subprocess,sys,re,collections
sys.path.insert(0,'/mnt/project-files/notes/item26')
from cap import N2
def val(s):
    m=re.fullmatch(r'cf(a*)',s)
    if m and len(m.group(1))>=2: return 2*len(m.group(1))-2
    m=re.fullmatch(r'c((?:fag)*)(fa)?',s)
    if m: return 2*(len(m.group(1))//3)+(0 if m.group(2) else -1)
    return None
random.seed(int(sys.argv[1]))
END='1001010110101'+'001'*3
tab=collections.defaultdict(collections.Counter)
for it in range(int(sys.argv[2])):
    L=[]; S=0
    tgt=random.randint(3,16)
    while S<tgt:
        j=random.choice([1,1,1,1,2]); L.append((j,random.randint(0,1))); S+=j
    L+= [(1,1)]*6+[(2,0)]
    W=''.join('1'+str(x)+'1'*(2*j-1)+'0' for j,x in L)+END
    r=subprocess.run(['./sigc','3000000000',W,'1'],capture_output=True,text=True,timeout=120).stdout
    if 'HALT' in r or '[' in r: continue
    n=N2(W); P=n//2; j=(P+1).bit_length()-1; d=P-(2**j-1)
    v=val(r.splitlines()[1].split()[4])
    tab[(n%2, bin(d)[2:].zfill(j) if j else '')][v]+=1
for k in sorted(tab, key=lambda k:(k[0],len(k[1]),k[1])): print(k[0], k[1].rjust(14), dict(tab[k]))
