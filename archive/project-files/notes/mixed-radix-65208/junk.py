import sys,re; sys.path.insert(0,'/tmp/mr')
from sim import *
from collections import Counter
st=['>',[1],[]];t=1;N=int(sys.argv[1]);n=0
CR=Counter();CL=Counter()
while t<N:
    k,s=step(st);t+=s;n+=1
    if n%499==0 or k in('<10','<0111/0'):
        r=tok(out(st[2]).rstrip('0') or '',RT); l=tok(out(st[1]).rstrip('0'),LT)
        # collapse runs
        for m in re.finditer(r'((?:\[[01]\])+)',r[2:] if False else r):
            CR[(st[0],r[max(0,m.start()-2):m.start()],m.group(1),r[m.end():m.end()+2],m.start()==0)]+=1
        for m in re.finditer(r'((?:\[[01]\])+)',l):
            CL[(st[0],l[max(0,m.start()-2):m.start()],m.group(1),l[m.end():m.end()+2],m.start()==0, m.end()==len(l))]+=1
print('R junk'); [print(v,k) for k,v in CR.most_common(40)]
print('L junk'); [print(v,k) for k,v in CL.most_common(40)]
