import sys; sys.path.insert(0,'/tmp'); sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py')
exec(open('/tmp/ovcheck.py').read().split("def sim(")[0])
from inc2 import inc2
for a in A:
    k,n,tp,h=starts[a]
    t=dict(enumerate(tp)); hh=h; q='C'; kk=0; res=None
    while kk<400000:
        y=t.get(hh,'0'); ac=M[ord(q)-65][3*int(y):3*int(y)+3]
        if ac[2]=='-': res='HALT'; break
        t[hh]=ac[0]; hh+=1 if ac[1]=='R' else -1; q=ac[2]; kk+=1
        if kk>50 and q=='C' and hh in (h-2,h+2) and t.get(hh)=='1' and t.get(hh+1)=='1' and ''.join(t.get(p,'0') for p in range(hh-4,hh))=='1000':
            res=(kk,hh-h); break
    hi=max(t)
    after=''.join(t.get(p,'0') for p in range(hh+2,hi+1))
    pb=[(o,parse(tp[h+2+o:],0)) for o in range(6)]; pb=[(o,d) for o,(d,e) in pb if e>=len(tp[h+2+o:].rstrip('0'))]
    pa=[(o,parse(after[o:],0)) for o in range(6)]; pa=[(o,d) for o,(d,e) in pa if e>=len(after[o:].rstrip('0'))]
    print(a,'n=%d'%n,res,'before',tp[h:h+2],pb[:1],'after',after[:0],pa[:1])
