import sys, itertools
sys.argv=[sys.argv[0],'10','0','1$']
exec(open('doomctx.py').read().split('body =')[0])
cnt=0
for e in [(2,3),(4,3),(6,3),(8,3)]:
  for pre in [(),((1,3),),((3,3),),((1,3),(1,3))]:
    for w in itertools.product([(1,3),(3,3),(5,3),(7,3)],repeat=3):
        t=pre+(e,)+w+((1,3),(1,0),(1,END))
        d=doom(t,10)
        if d is not None and d>=0: cnt+=1; print(fmt(t),d) if cnt<30 else None
print('doomed',cnt)
