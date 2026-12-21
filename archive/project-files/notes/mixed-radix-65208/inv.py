import re,sys
from collections import Counter
exec(open('tally.py').read().split("while steps<N:")[0].replace("N=int(sys.argv[1])","N=int(sys.argv[1])"))
tok=r'(0111|0000|0110|011011)*0*$'
rx={'>':re.compile(r'^(1|11)?'+tok),'<':re.compile(r'^'+tok)}
bad=Counter();ex={}
src=open('tally.py').read().split("while steps<N:")[1].split("print(steps")[0]
body="while steps<N:\n"+src.replace("    if k in","    Rs=''.join(map(str,R[::-1]))\n    if not rx[d].match(Rs):\n        bad[(k,d)]+=1; ex.setdefault((k,d),Rs[:40])\n    if False and k in")
exec(body)
print(steps,dict(bad));[print(k,v) for k,v in ex.items()]
