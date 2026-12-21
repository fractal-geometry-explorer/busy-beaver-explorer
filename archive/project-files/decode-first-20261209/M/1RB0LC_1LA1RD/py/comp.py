import sys
for line in sys.stdin:
    p=line.split()
    if len(p)<3: continue
    head=p[:3]; toks=p[3:]
    out=[];i=0
    while i<len(toks):
        j=i
        while j<len(toks) and toks[j]==toks[i]: j+=1
        out.append(toks[i] if j-i==1 else '%s^%d'%(toks[i],j-i)); i=j
    print(' '.join(head),' '.join(out))
