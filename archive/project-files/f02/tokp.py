import sys,re
def parse(s):
    # greedy parse into L,D0(o),D1(i), markers lower-case raw
    out=[];i=0;n=len(s)
    while i<n:
        if s.startswith('1010',i): out.append('L');i+=4
        elif s.startswith('100',i) or s[i:]=='10' or s[i:]=='1': out.append('I');i+=3
        elif s.startswith('000',i): out.append('O');i+=3
        else: out.append('['+s[i]+']');i+=1
    r=''.join(out)
    return re.sub(r'(L+|O+)',lambda m:m.group(1)[0]+(str(len(m.group(1))) if len(m.group(1))>1 else '')+' ',r)
for l in sys.stdin:
    k,s=l.split(); print(k,parse(s))
