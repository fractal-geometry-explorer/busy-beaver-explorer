import sys, itertools
sys.path.insert(0,'/home/user/w')
from mtab import *
from stdparse import parse
m=Machine.parse(sys.argv[1]); H=int(sys.argv[2])
for a,b in itertools.product(['1001','10010'],P):
    s=f"0^inf D> {'1000 '*6}(1000)^x {a} 1000 {b} {'1000 '*H}(1000)^y R"
    r=sweeps(m,symtm.Config.parse(s),60)
    print(a,b,r[0],r[1], parse(r[2][-1])[:4] if r[0]=='STD' else r[2][-1][:80] if r[2] else '')
