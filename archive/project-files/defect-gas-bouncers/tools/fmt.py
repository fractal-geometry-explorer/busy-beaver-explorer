import sys
from tm import parse
M,TR,TL,f=sys.argv[1:5]
T=parse(M)
TR={(ord(x[0])-65,int(x[1])) for x in TR.split(',')};TL={(ord(x[0])-65,int(x[1])) for x in TL.split(',')}
def walls(s):
    return [i for i in range(len(s)-1) if s[i]==s[i+1]]
def fmtw(s,o):
    # show string with walls marked
    return ''.join(s)
rows=[l.rstrip('\n').split('\t') for l in open(f)]
rows.sort(key=lambda r:-int(r[0]))
tot=0
for r in rows:
    cnt,first,last,side=map(int,r[:4]); s0,o0,b=r[4].split(); s1,o1,a,steps=r[5].split()
    o0=int(o0);o1=int(o1)
    d0='R' if (ord(s0)-65,int(b[o0])) in TR and T[(ord(s0)-65,int(b[o0]))] and T[(ord(s0)-65,int(b[o0]))][1]==1 else 'L'
    # exit dir: final state reading a[o1] travel
    rd=int(a[o1]) if 0<=o1<len(a) else None
    d1='R' if o1>=len(a)-1 else ('L' if o1<=0 else '?')
    kind='pass' if d0==d1 else 'reflect'
    def mark(s,o,st):
        return s[:o]+'['+st+']'+s[o:]
    print(f"{cnt:9d} {first:11d} {side:6d} {d0}->{d1} {kind:7s} {mark(b,o0,s0):30s} => {mark(a,o1,s1):30s} {steps}")
