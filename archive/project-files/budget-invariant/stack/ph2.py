import sys
from tab import run
from canon import canon
s=canon(eval(sys.argv[1])); r=eval(sys.argv[2])
print(s,r)
for i in range(40):
    o=run([(s,r)])[0]
    if isinstance(o,str): print(o); break
    s,r=o; print('  ',s[:7],r)
    if not r: break
