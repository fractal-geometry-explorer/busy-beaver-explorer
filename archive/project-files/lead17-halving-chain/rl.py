import sys,re
def runs(s):
    s=s.strip('0') if False else s
    toks=[]
    for m in re.finditer(r'(1+)(0*)',s): toks.append((len(m.group(1)),len(m.group(2))))
    return toks
def compress(toks,maxp=4):
    out=[];i=0
    while i<len(toks):
        best=(1,1)
        for p in range(1,maxp+1):
            k=1
            while toks[i+k*p:i+(k+1)*p]==toks[i:i+p] and i+(k+1)*p<=len(toks): k+=1
            if k*p>best[0]*best[1] and k>1: best=(p,k)
        p,k=best
        blk=' '.join('%d.%d'%t for t in toks[i:i+p])
        out.append(('(%s)^%d'%(blk,k)) if k>1 else blk); i+=p*k
    return ' '.join(out)
for line in sys.stdin:
    if line.startswith('STEP'): print(line.strip()); continue
    print(compress(runs(line.strip().lstrip('0')))[:int(sys.argv[1]) if len(sys.argv)>1 else 4000])
