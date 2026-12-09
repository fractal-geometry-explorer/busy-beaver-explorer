# read macro dump=1 lines; print round, the shape (separators) and counters whenever the shape (minus junction) changes
import sys,re
prev=None
for line in sys.stdin:
    if ' R:' not in line: continue
    f=line.split(); rnd=int(f[0]); steps=int(f[1])
    r=line.split(' R:')[1]
    toks=r.split()
    # toks: '1', '(00000010100)^n', junction, '(101)^k', sep, ...
    items=[]
    for t in toks:
        m=re.match(r'\((\d+)\)\^(\d+)$',t)
        if m: items.append((m.group(1),int(m.group(2))))
        else: items.append((t,1))
    # drop head literal + middle
    i=0
    while i<len(items) and not (len(items[i][0])==11 and items[i][1]>1): i+=1
    mid=items[i][1] if i<len(items) else 0
    rest=items[i+1:]
    # junction = literals before first b-run
    j=0; junc=''
    while j<len(rest) and not (rest[j][0] in ('101','110','011') and rest[j][1]>1): junc+=rest[j][0]*rest[j][1]; j+=1
    seps=[];cnts=[]; cur=''
    for w,k in rest[j:]:
        if w in ('101','110','011') and k>1:
            seps.append(cur); cur=''; cnts.append((w,k))
        else: cur+=w*k
    seps.append(cur)
    shape=tuple(seps[1:])  # separators after the first run
    if shape!=prev:
        print(rnd,steps,'mid',mid,'junc',junc,'|',' '.join('%s:%d %s'%(w,k,s) for (w,k),s in zip(cnts,seps[1:])))
        prev=shape
