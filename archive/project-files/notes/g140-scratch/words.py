import sys,re
# read tmrun lines "STEP [L|R W] tape..." ; expand; print as words
def expand(rle):
    out=[];hs=None
    for t in rle.split():
        if '>' in t: hs=t.split('>')[0]; t=t.split('>')[1]; out.append('|')
        if '^' in t:
            s,n=t.split('^'); out+= [s]*int(n)
        else: out.append(t)
    return ''.join(out),hs
W=[('0101111','z'),('0011','y'),('011','x')]
for line in sys.stdin:
    p=line.split()
    if not p[0].isdigit(): continue
    i=1
    if p[1] in 'LR': i=3
    s,hs=expand(' '.join(p[i:]))
    s=s.strip('0') if '|' not in s else s
    # tokenise greedily
    out=[];j=0
    while j<len(s):
        if s[j]=='|': out.append(hs+'>'); j+=1; continue
        for w,n in W:
            if s.startswith(w,j): out.append(n); j+=len(w); break
        else: out.append(s[j]); j+=1
    # compress
    c=[];
    for t in out:
        if c and c[-1][0]==t: c[-1][1]+=1
        else: c.append([t,1])
    print(p[0], ' '.join(f'{t}{k}' if k>1 else t for t,k in c))
