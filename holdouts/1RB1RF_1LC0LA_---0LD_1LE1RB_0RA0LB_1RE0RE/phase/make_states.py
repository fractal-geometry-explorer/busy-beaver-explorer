import sys
from macro import *
# text states of the real run after given phase counts
want=[int(x) for x in sys.argv[2:]];m=M(L=[0],R=[])
for i in range(1,max(want)+1):
    w=m.phase()
    if i in want:
        # leading blocks with k >= 2^56 and plain B separators
        k=[];j=0
        while j+2<len(w) and w[j][0]=='A' and w[j+1][0]=='B' and w[j+2]==['x',1]: k.append((w[j][1],w[j+1][1]));j+=3
        last=max(q for q,(a,b) in enumerate(k) if a>2**58)
        with open(f'{sys.argv[1]}{i}.txt','w') as f:
            f.write(f'{i} {last+1}\n')
            for q,(a,b) in enumerate(k[:last+1]): f.write(f'{a:x} {b if q<last else 5}\n')
            f.write(show(w[3*last+1:])+'\n')
