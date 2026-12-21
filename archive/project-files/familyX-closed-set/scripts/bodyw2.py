import sys, itertools
sys.path.insert(0,'.')
from rlang import FLang
from fix import run
from zparse import zparse
T='(D|o|i)'
maxw=int(sys.argv[2])
loose=[''.join(p) for n in range(1,maxw+1) for p in itertools.product('01',repeat=n)]
W='('+'|'.join('<%s>'%w for w in loose)+')'
generic='(<>|<0>|<00>|<10>|<110>|<010>)'+T+'*('+W+'('+T+'*'+W+')?'+T+'*)?'
inits=sys.argv[1].split(',')
L=FLang(inits+[generic],'<>')
res=run(L,None,inits=list(range(len(inits))))
print(res[0], res[1:4] if res[0]=='CLOSED' else '')
if res[0]=='BAD': print('bad window',res[1],'arg witness', ''.join(zparse(res[3])[1]), res[3][:60])
if res[0]=='EMPTY': print(res[2])
if res[0]=='CLOSED':
    import collections
    ws=collections.Counter()
    for q in L.A:
        w=L.wit.get(q,L.rep.get(q)); ws[''.join(zparse(w)[1])[:40]]+=1
    print(len(ws))
