import sys; sys.path.insert(0,'/tmp'); sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py')
from tailcheck import parse
from inc2 import inc2
MS=sys.argv[2]; M=MS.split('_'); PRE=sys.argv[3]
A=[int(x) for x in sys.argv[4].split(',')]
def isstart(tp,h):
    p=tp.find(PRE)
    if p<0: return None
    i=p+len(PRE); n=0
    while tp[i:i+4]=='1010': i+=4; n+=1
    if n>0 and h==i and tp[i:i+2]=='11' and tp[i+2:i+6]!='1010' and tp[i+2:i+6]!='1000': return n
    return None
starts={}
for l in open(sys.argv[1]):
    if l[0]=='W': continue
    k,h,lo,tp=l.split(); k=int(k); h=int(h)-int(lo)
    for a in A:
        if a-12000<k<a:
            n=isstart(tp,h)
            if n and (a not in starts or n>=starts[a][1]): starts[a]=(k,n,tp,h)
def sim(tp,h,q,stop):
    t=dict(enumerate(tp)); k=0
    while True:
        y=t.get(h,'0'); a=M[ord(q)-65][3*int(y):3*int(y)+3]
        if a[2]=='-': return 'HALT'
        t[h]=a[0]; h+=1 if a[1]=='R' else -1; q=a[2]; k+=1
        lo=min(t); 
        if q=='C' and k>20:
            s=''.join(t.get(p,'0') for p in range(lo,max(t)+1)); 
            n=isstart(s,h-lo)
            if n is not None or (s.find(PRE)>=0 and h-lo==s.find(PRE)+len(PRE)+4*len(s[s.find(PRE)+len(PRE):].split('11')[0])//4 and False): pass
            # stop at next increment start: C on "11" right after a run of binary digits (any digits)
            p=s.find(PRE)
            if p>=0:
                i=p+len(PRE); L=''
                while s[i:i+4] in('1010','1000'): L+='1' if s[i:i+4]=='1010' else '0'; i+=4
                if h-lo==i and s[i:i+2]=='11' and k>200: return k,L,s[i+2:].rstrip('0'),lo
for a in A:
    if a not in starts: print(a,'no start'); continue
    k,n,tp,h=starts[a]
    r=sim(tp,h,'C',None)
    S=tp[h+2:].rstrip('0')
    best=None
    for o in range(4):
        d,e=parse(('1'+S)[o:],0)
        if len(('1'+S)[o:])-e<=0 and (best is None): best=(o,d)
    best2=None
    for o in range(4):
        d,e=parse(('1'+r[2])[o:],0)
        if len(('1'+r[2])[o:])-e<=0 and best2 is None: best2=(o,d)
    print(a, 'n=%d'%n, 'steps',r[0], 'L->',r[1]); print('   R  ',best); print('   R\' ',best2)

print('---- absolute alignment')
for a in A:
    if a not in starts: continue
    k,n,tp,h=starts[a]
    t=dict(enumerate(tp)); hh=h; q='C'; kk=0; seen=False
    first=None
    while kk<200000:
        y=t.get(hh,'0'); ac=M[ord(q)-65][3*int(y):3*int(y)+3]
        t[hh]=ac[0]; hh+=1 if ac[1]=='R' else -1; q=ac[2]; kk+=1
        if hh<16: seen=True
        if seen and q=='C' and t.get(hh)=='1' and t.get(hh+1)=='1' and hh>=h-8 and hh<=h+8 and t.get(hh-4)=='1' and t.get(hh-3)=='0' and t.get(hh-2)=='0' and t.get(hh-1)=='0':
            first=(kk,hh); break
    kk,hh=first
    hi=max(t); after=''.join(t.get(p,'0') for p in range(h+2,hi+1)).rstrip('0'); before=tp[h+2:].rstrip('0')
    pre_after=''.join(t.get(p,'0') for p in range(min(t),h+2))
    # parse both from absolute offset h+2+o for o making 'before' parse fully
    for o in range(-3,4):
        sb=tp[h+2+o:].rstrip('0') if o>=0 else tp[h+2+o:].rstrip('0')
        d,e=parse(tp[h+2+o:],0)
        if e>=len(tp[h+2+o:].rstrip('0')): ob=o; db=d; break
    da,ea=parse(''.join(t.get(p,'0') for p in range(h+2+ob,hi+1)),0)
    print(a,'n=%d'%n,'next start after',kk,'steps at',hh-h,'| before',db,'| after',da)
