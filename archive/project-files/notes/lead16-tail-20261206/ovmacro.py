import sys; sys.path.insert(0,'/tmp'); sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py')
exec(open('/tmp/ovcheck.py').read().split("def sim(")[0])
from inc2 import inc2
def parse2(s):
    out='';i=0
    D={'000':'.','101':'X','001':'b','100':'a'}
    while i+3<=len(s):
        if s[i:i+4]=='0101': out+='|'; i+=4
        elif s[i:i+3] in D: out+=D[s[i:i+3]]; i+=3
        else: break
    return out,i
def tparse(t,p,hi):
    s=''.join(t.get(x,'0') for x in range(p,hi+1)).rstrip('0')+'000'; d,e=parse2(s); return d, s[e:].rstrip('0')
for a in A:
    k,n,tp,h=starts[a]
    t=dict(enumerate(tp)); hh=h; q='C'; kk=0; inread=None; last=0
    print('==',a,'n=%d'%n,'start h=%d'%h)
    nr=0
    while kk<400000 and nr<int(sys.argv[5]):
        if inread is None and q=='D' and hh>h+1 and t.get(hh-1)=='0' and t.get(hh-2)=='1' and t.get(hh-3)=='0':
            hi=max(t); w,_=tparse(t,hh,hi); inread=(hh,kk,w)
            seg=''.join(t.get(x,'0') for x in range(min(t),hh))
            print('  %6d gap(%d steps) start at %+d word %s'%(kk,kk-last,hh-h,w))
        y=t.get(hh,'0'); ac=M[ord(q)-65][3*int(y):3*int(y)+3]
        if ac[2]=='-': print('HALT'); break
        t[hh]=ac[0]; hh+=1 if ac[1]=='R' else -1; q=ac[2]; kk+=1
        if inread and hh<inread[0]-3:
            p,k0,w=inread; hi=max(t); w2,rest=tparse(t,p,hi)
            j=None; x=w
            for i in range(1,5000):
                x=inc2(x)
                if x==w2: j=i; break
            print('  %6d READ at %+d (%d steps) %s -> %s  inc^%s %s'%(kk,p-h,kk-k0,w,w2,j,('REST '+rest[:20]) if rest else ''))
            inread=None; last=kk; nr+=1
        if inread is None and kk>50 and q=='C' and hh==h+2 and t.get(hh)=='1' and t.get(hh+1)=='1' and ''.join(t.get(x,'0') for x in range(hh-4,hh))=='1000':
            print('  end',kk); break
