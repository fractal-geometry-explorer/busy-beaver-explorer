import sys; sys.path.insert(0,'.')
from tailcheck import parse
PRE='1010101101010110'
A=[18366787,191406229,447424258,1683723145,3829985704,8344874511,11326546178,17531522881,27117985648]
seq=[]
for l in open(sys.argv[1]):
    if l[0]=='W': continue
    k,h,lo,tp=l.split(); k=int(k); h=int(h)-int(lo)
    i=tp.find(PRE)+len(PRE); j=i
    while tp[j:j+4] in ('1010','1000'): j+=4
    if not (i<=h<j-2 and tp.startswith('11',j)): continue
    d,e=parse(tp[j+1:],0)
    seq.append((k,''.join('1' if tp[x:x+4]=='1010' else '0' for x in range(i,j,4)),d,tp[j+1+e:].rstrip('0'),tp[j:j+3]))
bursts=[]
for x in seq:
    if bursts and x[0]-bursts[-1][-1][0]<800: bursts[-1].append(x)
    else: bursts.append([x])
for a in A:
    near=[b[-1] for b in bursts if abs(b[-1][0]-a)<70000]
    bef=[x for x in near if x[0]<a][-1:]; aft=[x for x in near if x[0]>a][:3]
    print('OVERFLOW', a)
    for x in bef+aft: print('   ', x[0]-a, x[1], x[4], x[2], '+', x[3][:40])
