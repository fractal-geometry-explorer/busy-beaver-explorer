import re,sys
from collections import Counter
turned=Counter(); crossed=Counter()
for k,line in enumerate(open('words1e9.txt')):
    if k%7 or k<1000: continue
    s=line.strip(); M=[int(ch) for ch in s[1:]]
    i=0
    while i<len(M) and M[i]==1: i+=2
    # separators: spans of non-(13){2,} in body
    m=s[1:]
    for mt in re.finditer(r'(?<=1313)((?:(?!1313).)+?)(?=1313)',m):
        a,b=mt.span(1); sep=mt.group(1)
        if sep=='14': continue
        if b<=i: crossed[(sep,a%2)]+=1
        elif a<=i<b+1: turned[(sep,a%2,i-a)]+=1
print('turned at (sep, start parity, offset):'); [print(' ',k,v) for k,v in turned.most_common(20)]
print('crossed (sep,parity):'); [print(' ',k,v) for k,v in crossed.most_common(20)]
