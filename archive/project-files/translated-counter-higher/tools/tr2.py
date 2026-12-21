from f248 import build,T
import json,sys
F=json.load(open('/mnt/project-files/translated-counter-higher/frozen_walkers.json'))
def trace(toks,steps,lo_off=-40,hi=16):
    tape,L=build(toks); h=-1;q=0;prevd=None
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)]
        if d!=prevd and st>=int(sys.argv[2]):
            s=''.join(('['+'ABCDEF'[q]+']' if i==h else '')+str(tape.get(i,0)) for i in range(lo_off,hi))
            print(st,s)
        prevd=d;tape[h]=w;h+=d;q=nq
trace(F[sys.argv[1]],int(sys.argv[3]))
