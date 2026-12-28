"""Planted halts for c/hunt_jump.c: starts (x, c) that halt after exactly R + 1 rounds, found by stepping the round map back from halting states.

    gcc -O3 -march=native -o hunt_jump c/hunt_jump.c -lm
    python3 py/plant.py ./hunt_jump 3867400000000000      # about 20 s; S near this number (1 or 2 mod 3 plus a multiple of 3)
"""
import random,subprocess,sys
random.seed(5)
def back(S1,d1):
    r=[]
    S=S1-5
    if (d1+2*S+8)%3==0:
        d=(d1+2*S+8)//3
        if 2<=d<=S+2: r.append((S,d))
    S=S1-3
    if 2*(d1-8-S)%3==0:
        d=2*(d1-8-S)//3
        if d<0 and d%2==0 and d>=2-2*S: r.append((S,d))
    S=S1-5
    if (2*(d1-S)-17)%3==0:
        d=(2*(d1-S)-17)//3
        if d<0 and d%2 and d>=2-2*S: r.append((S,d))
    return [q for q in r if (q[0]-q[1]+2)%3==0]
ok=0
for S0 in [int(sys.argv[2])]:
    for R in (1000,2000,4000):
        gen=set()
        for j in range(4000):
            S=S0+3*j; d=random.randrange(2)
            if (S-d+2)%3==0: gen.add((S,d))
            else:
                d=1-d
                if (S-d+2)%3==0: gen.add((S,d))
        for t in range(R):
            gen={p for q in gen for p in back(*q)}
            if not gen: break
            if len(gen)>2500: gen=set(random.sample(sorted(gen),2500))
        for S,d in random.sample(sorted(gen),min(25,len(gen))):
            x=(S-d+2)//3
            o=subprocess.run([sys.argv[1],'--bench','1e6',str(x),str(S-x)],capture_output=True,text=True).stdout
            assert o.startswith('HALT at round %d '%(R+1)),(S,d,R,o); ok+=1
        print(S0,R,len(gen),'starts, checked',ok)
