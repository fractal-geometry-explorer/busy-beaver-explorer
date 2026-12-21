import sys, random, time
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/py')
import fast
random.seed(5)
for i in range(10):
    n=random.randint(1,4); ds=[random.randint(1,100) for _ in range(n)]
    t0=time.time()
    for e,(cyc,steps,a,new) in enumerate(fast.events(ds,6)):
        print(i,ds,e,f"{cyc:.2e}",a.bit_length(),round(time.time()-t0,2),fast.exit_.cache_info().currsize,flush=True)
        if new is None: print("HALT");break
