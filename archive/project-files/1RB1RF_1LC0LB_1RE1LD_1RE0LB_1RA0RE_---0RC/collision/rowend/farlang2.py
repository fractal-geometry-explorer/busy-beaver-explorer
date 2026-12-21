exec(open('exact.py').read())
import sys, random
random.seed(int(sys.argv[1])); n=int(sys.argv[2])
X=enc('[1100] [0100] [0101] 1^6 2 [0111] [0111] [0111] [0111] '+'[0110] '*10)
log=[]
def short(s):
    import re
    return re.sub(r'(\[0110\] ){3,}',lambda m:'Z^%d '%(len(m.group(0))//7),s+' ')
for i in range(n):
    s=show(X).split(); near=s[3:]
    if random.random()<0.01 and near[0].startswith('1^') and int(near[0][2:])>=4:
        k=int(near[0][2:]); X=enc(' '.join(s[:3])+' 2 0 1^%d '%(k-2)+' '.join(near[1:])); log.append((i,'INJECT'))
    r=sendx(4,X)
    if r[0]!='ok':
        [print(l) for l in log if l[1]=='INJECT' or 1]
        print('FAIL',r[0],i,short(show(X))); break
    X=r[1]; log.append((i,short(show(X))))
