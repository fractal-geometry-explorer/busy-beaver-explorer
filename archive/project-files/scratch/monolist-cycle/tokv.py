import sys,re
# tokenize left (far->head) and right (head->far) greedily with given word list, run-length
W=sys.argv[1].split(',')
def tok(s):
    out=[];i=0
    while i<len(s):
        for w in W:
            if s.startswith(w,i): out.append(w); i+=len(w); break
        else: out.append(s[i]); i+=1
    r=[];prev=None;c=0
    for x in out:
        if x==prev: c+=1
        else:
            if prev is not None: r.append(prev+('^%d'%c if c>1 else ''))
            prev=x;c=1
    if prev is not None: r.append(prev+('^%d'%c if c>1 else ''))
    return ' '.join(r)
for line in sys.stdin:
    p=line.split()
    if len(p)<4: print(line.strip()); continue
    t,s,L,R=p
    L=L.lstrip('0'); R=R.rstrip('0')
    print(t,s,'L:',tok(L)[-int(sys.argv[2]):],' || R:',tok(R)[:int(sys.argv[2])])
