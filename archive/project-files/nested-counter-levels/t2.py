import sys
from trace import *
W={'Z':'101010','O':'10','T':'100000'}
def cells(spec):
    s=''
    for tok in spec.split():
        r,w=tok[1:].split(']')
        s+='1000'*int(r)
        if w=='': s+='100'
        elif w in W: s+=W[w]
        else:
            a,b=w[1:].split('_'); s+='1'*int(a)+'0'*int(b)
    return s
o=trace(cells(sys.argv[1]),int(sys.argv[2]))
prev=None
for l in o:
    key=' '.join(l.split()[:int(sys.argv[3])])
    if key!=prev: print(l[:150])
    prev=key
print(len(o), o[-1][:200])
