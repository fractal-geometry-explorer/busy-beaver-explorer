import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py')
from tailcheck import parse
PRE=sys.argv[3] if len(sys.argv)>3 else '1010101101010110'
def lw(tp):
    p=tp.find(PRE); i=p+len(PRE); L=''
    while tp[i:i+4] in ('1010','1000'): L+='1' if tp[i:i+4]=='1010' else '0'; i+=4
    d,e=parse(tp[i:],0); rest=tp[i+e:].rstrip('0')
    return tp[:p].lstrip('0'), L, d, rest
A=[int(x) for x in sys.argv[2].split(',')]
rows=[]; prev=False; ptp=None; fs=None
for l in open(sys.argv[1]):
    if l[0]=='W': prev=False; fs=None; continue
    k,h,lo,tp=l.split(); k=int(k); h=int(h)-int(lo)
    p=tp.find(PRE)+len(PRE); j=p
    while tp[j:j+4] in('1010','1000'): j+=4
    if fs is None or h>fs+12: fs=j
    cur=h<fs-3
    if cur and not prev and ptp: rows.append((k,ptp))
    prev=cur; ptp=tp
N=int(sys.argv[4]) if len(sys.argv)>4 else 3
for a in A:
    near=[r for r in rows if -40000<r[0]-a<70000]
    bef=[r for r in near if r[0]<a][-1:]; aft=[r for r in near if r[0]>a][:N]
    print('== overflow',a)
    for k,tp in bef+aft:
        x,L,d,rest=lw(tp); print('  %+7d'%(k-a), x, L, d, ('REST '+rest[:40]) if rest else '')
