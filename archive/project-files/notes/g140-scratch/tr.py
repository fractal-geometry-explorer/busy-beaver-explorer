import sys,subprocess
sys.path.insert(0,'.')
from dtest import tape
W=[('0101111','z'),('0011','y'),('011','x')]
def tok(s):
    out=[];j=0
    while j<len(s):
        for w,n in W:
            if s.startswith(w,j): out.append(n); j+=len(w); break
        else: out.append(s[j]); j+=1
    c=[]
    for t in out:
        if c and c[-1][0]==t: c[-1][1]+=1
        else: c.append([t,1])
    return ' '.join(f'{t}{k}' if k>1 else t for t,k in c)
ds=eval(sys.argv[1])
import os
o=subprocess.run(['./dsimt','100000000'],input=tape(ds),capture_output=True,text=True,env=dict(os.environ,TR='1')).stdout.split('\n')
for l in o:
    p=l.split()
    if len(p)==2 and p[1][0] in '01': print(p[0],tok(p[1]))
    else: print(l)
