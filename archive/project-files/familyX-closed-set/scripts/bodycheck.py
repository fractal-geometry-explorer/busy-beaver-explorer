import sys
sys.path.insert(0,'.')
from rlang import FLang
from fix import run
from zparse import zparse
fronts=sys.argv[1].split(',')
inits=[int(x) for x in sys.argv[2].split(',')]
body=sys.argv[3] if len(sys.argv)>3 else '(D|o|i)*(<11>|<011>|<001>)?'
L=FLang(fronts,body)
res=run(L,None,inits=inits)
print(res[0])
if res[0]=='CLOSED':
    print(res[1:])
    import collections
    print('arg fronts:',collections.Counter(tuple(L.which(q)) for q in L.A))
elif res[0]=='BAD': print(res[1],res[3][:80],res[4])
else: print(res[1] if not res[1] or len(str(res[1]))<200 else str(res[1])[:200], res[2], zparse(res[2])[1] if res[2] else '')
