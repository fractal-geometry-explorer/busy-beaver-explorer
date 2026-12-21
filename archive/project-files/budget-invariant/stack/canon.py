import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
def canon(s):
    w=S.build(s); pad=5
    tape=[0]*pad+[int(c) for c in w]+[0]*3
    h=pad+len(w)
    out=S.parse_stack(tape,h)
    while len(out)>1 and out[-1]==(0,0): out.pop()
    return out
