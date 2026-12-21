# build left DFA by explicit state machine on symbolic states
import itertools
states={}; trans={}
def S(x):
    if x not in states: states[x]=len(states)
    return states[x]
def step(st,b):
    kind=st[0]
    if kind=='Z': return ('Z',) if b==0 else ('H',1)
    if kind=='H':  # first run, count mod 3 (store 1,2,0)
        c=st[1]
        if b==1: return ('H',(c+1)%3)
        return ('S',) if c==0 else ('T',0,1)   # H ≡0 -> blocks; else it's a tail
    if kind=='S':  # just after a separator 0
        return ('B',1) if b==1 else ('T',0,2)
    if kind=='B':
        c=st[1]
        if b==1: return ('B',(c+1)%3)
        return ('S',) if c==2 else ('T',0,1)
    if kind=='T':  # after the "last" clean part: (runs_after, zeros_in_current)
        r,z=st[1],st[2]
        if b==0:
            return None if z>=2 else ('T',r,z+1)
        # b==1: start/continue a free run
        return ('Y',r+1) if r<1 else None
    if kind=='Y':
        r=st[1]
        if b==1: return ('Y',r)
        return ('T',r,1)
    raise
start=('Z',); S(start); todo=[start]
while todo:
    s=todo.pop()
    for b in (0,1):
        n=step(s,b)
        if n is None: trans[(s,b)]=None; continue
        new=n not in states; S(n); trans[(s,b)]=n
        if new: todo.append(n)
inv={v:k for k,v in states.items()}
with open('Lmod.dfa','w') as f:
    f.write(f"{len(states)} 0\n")
    for i in range(len(states)):
        s=inv[i]; f.write(" ".join(str(states[trans[(s,b)]]) if trans[(s,b)] is not None else "-1" for b in (0,1))+"\n")
print(len(states), states)
