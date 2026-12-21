from sim import *
M='1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA'
T=parse(M)
def run(init,h,q,stopat,N=2000):
    tape={i+10:int(c) for i,c in enumerate(init)}; p=h+10; s=q
    for n in range(N):
        r=tape.get(p,0);x=T[(s,r)]
        if x is None: return 'HALT',tape
        w,d,s2=x; tape[p]=w; p+=d; s=s2
        if p>=stopat+10: return 'out',tape
        if p<0: return 'left',tape
    return 'N',tape
for a in range(1,9):
  for rest in ['111','11','1111','1']:
    init='1'*a+'0'+'1'+'0'+rest
    res,tape=run(init,len(init)-1,2,len(init)+1)
    st=''.join(str(tape.get(i,0)) for i in range(5,len(init)+14)).rstrip('0')
    print(a,rest,res,'00000'+init,'->',st)
