import sys,re
sys.path.insert(0,'/tmp/l49'); from call import parse,call
M=sys.argv[1]; R=int(sys.argv[2])
T=parse(M)
toks=[('a0','01001010'),('a1','11001010'),('d0','01010'),('d1','11010'),('t','1010')]
r=[1]
from collections import Counter
ends=Counter()
for i in range(R):
    r=call(T,[1,0]+r)
    if not isinstance(r,list): print('FAIL',r);break
    s=''.join(map(str,r)); out=[];p=0
    while True:
        for n,w in toks:
            if s.startswith(w,p): out.append(n);p+=len(w);break
        else: break
    rest=s[p:]
    ends[rest]+=1
    if i>R-4: print(i,len(s),' '.join(out[-12:]),'| END',rest)
print(ends.most_common(15))
