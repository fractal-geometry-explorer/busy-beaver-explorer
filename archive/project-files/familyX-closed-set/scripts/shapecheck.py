import sys,re
sys.path.insert(0,'.')
from rlang import RLang
from fix import run
shapes=[l.split()[1] for l in open(sys.argv[1]).read().split('\n')[1:] if l.strip()]
fronts=sorted(set(s.split('|')[0] for s in shapes))
body='(D|o|i)*(<11>|<011>|<001>)?'
rx='('+'|'.join(f if f else '<>' for f in fronts)+')'+body
print(len(fronts), rx[:300])
L=RLang(rx)
res=run(L,'0011100')
print(res[0], res[1:] if res[0]!='EMPTY' else (res[2][:120] if res[2] else None))
if res[0]=='EMPTY':
    from zparse import zparse
    print(zparse(res[2])[1])
