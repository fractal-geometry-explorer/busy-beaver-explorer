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
    return ' '.join(r)
for line in sys.stdin:
    p=line.split()
    tape=p[-1]; L,R=tape.split('|')
    print(' '.join(p[:-1]),'::',tok(L.lstrip('0')),'  @@  ',tok(R.rstrip('0')))
