from sweep import sweep
import re
w='01010101010101111100101100100100000'
for k in range(40):
    m=re.match(r'0(10)*',w); b=m.end()
    c=w[b:]
    v=sum(1<<i for i,x in enumerate(c) if x=='1')
    print(k, (b-1)//2, len(c), c, v)
    w=sweep(w)[1]
