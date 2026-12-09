import sys,re
def tokr(s):
    # tokenize from the right: b=110, a=10, 0
    out=[];i=len(s)
    if s.endswith('1'): out.append('1'); i-=1
    while i>0:
        if s[max(0,i-3):i]=='110': out.append('b');i-=3
        elif s[max(0,i-2):i]=='10': out.append('a');i-=2
        elif s[i-1]=='0': out.append('0');i-=1
        else: out.append('1');i-=1
    t=''.join(reversed(out))
    t=re.sub(r'(0000000aa)+$','',t)
    return re.sub(r'b{3,}',lambda m:'(%d)'%len(m.group()),t)
for line in sys.stdin:
    f=line.split()
    if 'R:' not in line: continue
    r=line.split('R:')[1].strip()
    print('%5s %s %s %110s'%(f[0],f[1],f[3],tokr(r)))
