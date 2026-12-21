from fst import *
import re
def cz(s):
    return re.sub(r'(01){3,}',lambda m:f'(01)^{len(m.group(0))//2}',re.sub(r'(10){3,}',lambda m:f'(10)^{len(m.group(0))//2}',s))
d=60
start=[(3,(1,1)),(2,(1,0,1,0))]
seen={};todo=[(s,0,'') for s in start]
while todo:
    s,depth,path=todo.pop(0)
    if s in seen or depth>9: continue
    seen[s]=path
    for tau in (1,2):
        try: r=macro(s[0],s[1],tau,d)
        except Over: print('over',s,path); continue
        if r[0]=='halt': print('HALT', 'ABCDEF'[s[0]],cz(''.join(map(str,s[1]))),'tau',tau,'path',path+str(tau)); continue
        todo.append(((r[0],r[1]),depth+1,path+str(tau)))
pats={}
for s,p in seen.items():
    key=('ABCDEF'[s[0]],cz(''.join(map(str,s[1]))).rstrip('0'))
    pats.setdefault(re.sub(r'\^\d+','^n',key[1]) and (key[0],re.sub(r'\^\d+','^n',key[1])),[]).append(p)
for k,v in sorted(pats.items()): print(k,len(v),v[:3])
