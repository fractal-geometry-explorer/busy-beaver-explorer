# word-level macro machine for the tail: (word, state, side) -> (word', state', side') ; side 'L' = enters at left cell moving right
import sys
sys.path.insert(0,'/tmp/col')
from scaled import T
def cross(w, st, side):
    t=[int(c) for c in w]; h=0 if side=='L' else 3; n=0
    while 0<=h<4:
        o=T[st][t[h]]
        if o is None: return (''.join(map(str,t)),'HALT',None)
        t[h],d,st=o; h+=d; n+=1
        if n>1000: return (''.join(map(str,t)),'LOOP',None)
    return (''.join(map(str,t)), st, 'R' if h==4 else 'L')
alph={'1000','1001','1011'}; todo=list(alph); tab={}
while todo:
    w=todo.pop()
    for st in 'ABCDEF':
        for side in 'LR':
            r=cross(w,st,side); tab[(w,st,side)]=r
            if r[0] not in alph: alph.add(r[0]); todo.append(r[0])
print(len(alph), sorted(alph))
