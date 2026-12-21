import sys,re
# read sim output lines; re-expand RLE tape, then tokenize greedily with given words
words=sys.argv[1].split(',')  # e.g. a=10,s=01100
W=[(w.split('=')[0],w.split('=')[1]) for w in words]
for line in sys.stdin:
    if ':' not in line: print(line.strip()); continue
    head,body=line.split(':',1)
    t=''
    for tok in body.split():
        if '^' in tok: c,n=tok.split('^'); t+=c*int(n)
        else: t+=tok
    out=[];i=0
    while i<len(t):
        for name,w in W:
            if t.startswith(w,i): out.append(name); i+=len(w); break
        else: out.append(t[i]); i+=1
    # RLE out
    r=[];j=0
    while j<len(out):
        k=j
        while k<len(out) and out[k]==out[j]: k+=1
        r.append(out[j] if k-j==1 else f"{out[j]}^{k-j}"); j=k
    print(head+': '+' '.join(r)[:400])
