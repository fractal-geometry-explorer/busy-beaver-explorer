# python3 fallback.py LIST AUT > out : the list of crossings, but where it has no answer the deep side may answer anything (AUT from attractor/signals.py 4 2)
import sys
def rd(f):
    L=open(f).read().split('\n');n=int(L[0]);E=[tuple(map(int,l.split())) for l in L[1:] if l.strip()];return n,E
n,E=rd(sys.argv[1]);m,F=rd(sys.argv[2])
has={(a,o) for a,o,i,b in E}
out=list(E)+[(a+n,o,i,b+n) for a,o,i,b in F]
for a in range(n):
    for o in range(6):
        if (a,o) not in has:
            out+=[(a,o,i,b+n) for a2,o2,i,b in F if a2==0 and o2==o]
print(n+m)
for e in out: print(*e)
