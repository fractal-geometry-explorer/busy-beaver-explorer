import re
from collections import Counter
C=Counter()
for k,line in enumerate(open('words1e9.txt')):
    if k%5 or k<1000: continue
    s=line.strip(); c=s[0]; m=s[1:]
    # tokenize greedily: 13 -> X, 14 -> Y, else char
    i=0; toks=[]
    while i<len(m):
        if m[i:i+2]=='13': toks.append('X'); i+=2
        elif m[i:i+2]=='14': toks.append('Y'); i+=2
        else: toks.append(m[i]); i+=1
    # first non X/Y cluster
    j=0
    while j<len(toks) and toks[j] in 'XY': j+=1
    nx=j
    cl=''
    while j<len(toks) and toks[j] not in 'XY': cl+=toks[j]; j+=1
    nxt=toks[j] if j<len(toks) else '$'
    C[(c,cl+nxt,nx%2)]+=1
for k,v in sorted(C.items(),key=lambda x:-x[1])[:30]: print(k,v)
