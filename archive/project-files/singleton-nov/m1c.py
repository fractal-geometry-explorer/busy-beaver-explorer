import sys,re
sys.path.insert(0,'/mnt/project-files/singleton-nov')
from tokrle import tokrle
K=int(sys.argv[1]); prev=None; pl=None
def compact(t):
    s=' '.join(t)
    s=s.replace('[1.1]x6 2.1 4.1','a').replace('[1.1]x6 2.1 1.2','b').replace('[2.1]x2','c')
    s=re.sub(r'\[3\.1\]x(\d+)',r'W\1',s); s=re.sub(r'\[1\.1\]x(\d+)',r'w\1',s)
    return s.split()
for l in sys.stdin:
    if '|' not in l: print(l.strip());continue
    h,r=l.split('|',1)
    c=compact(tokrle(r.split(),4))
    body=c[:-1]  # drop boundary token
    key=tuple(re.sub(r'\d+','',x) for x in body[1:] if re.match(r'[Ww]\d+$|[abc]$',x))
    if key!=prev:
        print('->',h.split()[0],' '.join(c[-K:]))
    prev=key; pl=h.split()[0]+' '+' '.join(c[-K:])
