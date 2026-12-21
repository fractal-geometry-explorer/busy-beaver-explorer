import sys
sys.path.insert(0,'/mnt/project-files/notes/item26')
from cap import N2
for line in open('/tmp/w/vis130.txt'):
    f=line.split()
    if len(f)<4 or f[2]!='NEW' or float(f[0])<900: continue
    n=N2(f[3]); P=n//2; j=(P+1).bit_length()-1; d=P-(2**j-1)
    b=bin(d)[2:].zfill(j) if j else ''
    print(f[0], 'j',j,'par',n%2,'d bits(high..low)', b[:12]+'...'+b[-24:] if len(b)>40 else b)
