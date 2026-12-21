import sys,random; MYA=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/w2.py').read().split('random.seed(int(MYA[1]))')[0])
random.seed(int(MYA[1])); worst=-99; ex=None; slopes=[]; tails=[]
cands=[list('a'*8+'aD'*k) for k in (5,20,100)]+[list('a'*9+'Da'*k+'D') for k in (5,20,100)]
for _ in range(int(MYA[2])):
    F=None
    while F is None: F=gen(random.randint(10,150),random.choice([0.35,0.45,0.5,0.55]))
    cands.append(F)
for F in cands:
  for I in ['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb']:
    old=Pt+F+list(I); new=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I)))
    n0=40; n1=40+len(F); en=ev(new)
    m=max(en[n0:n1+1])
    if m>worst: worst,ex=m,''.join(F)
    # count of f digits vs drop
    nd=sum(1 for t in F if t!='D'); slopes.append((en[n1]+8, len(F), nd))
    # tail contribution: new tokens from old I start to before new I
    tails.append(sum(2.0**x for x in en[n1:len(new)-17]))
print('max e_new over old f indices (incl. end):',worst, ex[:40])
print('e_new at f end +8 vs len(f), #digits: worst rel', max((s[0]/max(1,s[2])) for s in slopes))
print('tail contribution range %.4f %.4f'%(min(tails),max(tails)))
