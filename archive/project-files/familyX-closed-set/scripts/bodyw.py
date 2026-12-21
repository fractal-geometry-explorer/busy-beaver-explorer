import sys, itertools
sys.path.insert(0,'.')
from rlang import FLang
from fix import run
from zparse import zparse
import collections
T='(D|o|i)'
loose=[''.join(p) for n in (1,2,3) for p in itertools.product('01',repeat=n)]
W='('+'|'.join('<%s>'%w for w in loose)+')'
body=T+'*('+W+T+'*)?'
fronts=sys.argv[1].split(',')
inits=[int(a) for a in sys.argv[2].split(',')]
L=FLang(fronts,body)
res=run(L,None,inits=inits)
print(res[0], res[1:4] if res[0]!='EMPTY' else (res[1] if not isinstance(res[1],tuple) else res[1][0], res[2]))
if res[0]=='BAD': print('arg witness', ''.join(zparse(res[3])[1]), res[4])
