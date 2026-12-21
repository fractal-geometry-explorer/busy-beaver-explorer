import sys
from ev2 import events, comp
tl=eval(sys.argv[1])
ev=events(tl)
def ttype(i):
    if i<4: return 'w'
    if i==4: return 's'
    return str(tl[i-5])
for e in ev:
    if len(e)==4:
        i,q,lead,bl=e
        print(f"tok{i}({ttype(i)}) q={q} R=1^{lead} | {comp(bl)}")
    else: print(e)
