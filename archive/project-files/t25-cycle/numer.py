import sys
from parse import tokL,tokR,rle
def runs(toks,sep,unit):
    # returns string: sequence with numbers for unit-runs, separators shown as '|', other symbols literal
    out=[];n=None
    for t in toks:
        if t==unit: n=(n or 0)+1; continue
        if n is not None: out.append(str(n)); n=None
        out.append('.' if t==sep else t)
    if n is not None: out.append(str(n))
    return ' '.join(out)
def compress(s):
    # compress repeated ". k" patterns
    p=s.split(); r=[]; i=0
    while i<len(p):
        if p[i]=='.' and i+1<len(p) and p[i+1].isdigit():
            j=i; k=0
            while j+1<len(p) and p[j]=='.' and p[j+1]==p[i+1]: j+=2; k+=1
            r.append('.%s'%p[i+1]+('x%d'%k if k>1 else '')); i=j
        else: r.append(p[i]); i+=1
    return ' '.join(r)
for line in sys.stdin:
    p=line.split()
    if p[0]=='HALT': print(line); continue
    if len(p)==4: step,st,pos,tape=p   # snap format
    else: step,st,pos,tape=p[1],p[2],p[3],p[5]
    L,R=tape.split('|'); L=L.replace('_',''); R=R.replace('_','').rstrip('0')
    print(step,st,compress(runs(tokL(L),'d','c')),' [%s] '%st,compress(runs(tokR(R),'b','a')))
