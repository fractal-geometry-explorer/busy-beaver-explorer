import sys
PRE='1010101101010110'
def tk(tp):
    i=tp.find(PRE)+len(PRE); out=''
    while i<len(tp):
        if tp[i:i+4]=='1010': out+='1'; i+=4
        elif tp[i:i+4]=='1000': out+='0'; i+=4
        elif tp[i:i+3]=='110': out+=' S '; i+=3
        else: out+=' ['+tp[i:].rstrip('0')[:70]+']'; break
    return tp[:tp.find(PRE)].lstrip('0')+'|'+out
A=[int(x) for x in sys.argv[2].split(',')]
rows=[]; base=None; fs=None; prev=False; ptp=None
for l in open(sys.argv[1]):
    if l[0]=='W': base=int(l.split()[1]); prev=False; fs=None; continue
    k,h,lo,tp=l.split(); k=int(k); h=int(h)-int(lo)
    p=tp.find(PRE)+len(PRE); j=p
    while tp[j:j+4] in('1010','1000'): j+=4
    if fs is None or h>fs+12: fs=j
    cur=h<fs-3
    if cur and not prev: rows.append((k,ptp))
    prev=cur; ptp=tp
for a in A:
    near=[r for r in rows if -40000<r[0]-a<70000]
    bef=[r for r in near if r[0]<a][-1:]; aft=[r for r in near if r[0]>a][:3]
    print('== overflow',a)
    for k,tp in bef+aft: print('  %+7d'%(k-a), tk(tp))
