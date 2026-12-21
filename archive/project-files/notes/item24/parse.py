import sys,re,collections
# shapes file lines: count shape ; reconstruct with A meaning (10)^k k>=2 (unknown k)
# parse word (before trailing 'A1B...' or '1B') as 100 + digits; digit regex: (10)*(1000|1100|0100) where A counts as (10)^{>=2}
dig=re.compile(r'(?:A|10)*(?:1000|1100|0100|A00)')
fail=collections.Counter(); ok=0
for line in open(sys.argv[1]):
    c,s=line.split()
    c=int(c)
    m=re.match(r"^(.*?)(A|10)1B(A|10|1010)?$",s)
    if not m: fail['nomatch '+s]+=c; continue
    w=m.group(1)
    if not w.startswith('100'): fail['top '+w[:12]]+=c; continue
    rest=w[3:]
    # greedy parse
    pos=0; good=True
    while pos<len(rest):
        mm=dig.match(rest,pos)
        if not mm or mm.end()==pos: good=False;break
        pos=mm.end()
    if good: ok+=c
    else: fail['rest '+rest[pos:pos+14]]+=c
print('ok',ok)
for k,v in fail.most_common(40): print(v,k)
