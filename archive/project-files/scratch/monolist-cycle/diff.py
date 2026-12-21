import sys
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
    return r
prev=None
for line in sys.stdin:
    p=line.split(); tape=p[-1]
    L,R=tape.split('|'); T=tok(L.lstrip('0'))+['<%s>'%p[2][0]]+tok(R.rstrip('0'))
    if prev is None: print(' '.join(p[:-1]),' '.join(T)); prev=T; continue
    i=0
    while i<min(len(T),len(prev)) and T[i]==prev[i]: i+=1
    j=0
    while j<min(len(T),len(prev))-i and T[-1-j]==prev[-1-j]: j+=1
    print(' '.join(p[:4]),'pre=%d suf=%d'%(i,j),' '.join(prev[i:len(prev)-j]),' ==> ',' '.join(T[i:len(T)-j]))
    prev=T
